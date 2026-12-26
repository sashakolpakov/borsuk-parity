module

public import BorsukParity.SICExact
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Filter.Finite

@[expose] public section

/-! Uniform separation from unattained score patterns. For each pattern
the attainable error tolerances form a closed set, by compactness.
There are only finitely many patterns, so one positive tolerance works
for all of them. -/

open Set Filter
open scoped Topology InnerProductSpace

namespace BorsukParity.SIC

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {s : I → E}

private theorem pattern_gap (hc : IsCompact C) (s : I → E) (Z : Finset I) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ x ∈ C,
      (∀ i, |score s x i - (if i ∈ Z then 0 else 1/2)| ≤ 12*δ) → ExactZeros C s Z := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let t (i : I) : ℝ := if i ∈ Z then 0 else 1/2
  let A (i : I) := {p : ℝ × C | |score s (p.2:E) i - t i| ≤ 12*p.1}
  have hA (i : I) : IsClosed (A i) := by
    unfold A score
    exact isClosed_le (by fun_prop) (by fun_prop)
  have hclosed := isClosedMap_fst_of_compactSpace (⋂ i, A i) (isClosed_iInter hA)
  by_cases h : ExactZeros C s Z
  · exact Eventually.of_forall fun _ _ _ _ => h
  have hz : (0:ℝ) ∉ Prod.fst '' (⋂ i, A i) := by
    rintro ⟨⟨δ,x⟩,hp,he⟩
    change δ = 0 at he
    subst δ
    apply h
    refine ⟨x,x.property,fun i => ?_⟩
    have hi : |score s (x:E) i - t i| ≤ 12*0 := mem_iInter.mp hp i
    rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at hi
    exact hi
  filter_upwards [hclosed.isOpen_compl.mem_nhds hz] with δ hδ x hx hb
  exact (hδ ⟨(δ,⟨x,hx⟩),mem_iInter.mpr hb,rfl⟩).elim

/-- A nearly extremal triple of small scores must be a zero pattern
realized somewhere in the same compact set. -/
theorem gap (hc : IsCompact C) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000000 ∧ ∀ Z : Finset I, Z.card = 3 → ∀ x ∈ C,
      (∀ i ∈ Z, score s x i ≤ 12*δ) → (∀ i ∉ Z, 1/2-12*δ ≤ score s x i) →
      (∀ i, 0 ≤ score s x i) → (∀ i, score s x i ≤ 1/2+δ) → ExactZeros C s Z := by
  have h : ∀ᶠ δ : ℝ in 𝓝 0, ∀ Z : Finset I, ∀ x ∈ C,
      (∀ i, |score s x i - (if i ∈ Z then 0 else 1/2)| ≤ 12*δ) → ExactZeros C s Z :=
    eventually_all.mpr (pattern_gap hc s)
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo (0:ℝ) (1/1000000) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨δ,hp,hh⟩ := (hδ.and (h.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ,hp.1,hp.2.le,fun Z _ x hx hl hr hn hu => hh Z x hx ?_⟩
  intro i
  by_cases hi : i ∈ Z
  · rw [ite_eq_left hi,sub_zero,abs_of_nonneg (hn i)]
    exact hl i hi
  · rw [ite_eq_right hi,abs_le]
    constructor <;> linarith [hr i hi,hu i,hp.1]

end BorsukParity.SIC
