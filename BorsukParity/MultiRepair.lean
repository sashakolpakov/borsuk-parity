module

public import BorsukParity.LargeCovers
public import BorsukParity.DoubleTrials

@[expose] public section

/-! The deterministic part of the finite multiplicity argument. If neither
endpoint of a chord has s original labels, each level from the sum of
their counts through 2s−2 supplies at least one new label. The residual
set can therefore receive s copies of one final piece. -/

open Set Metric BorsukFormal
open scoped Classical

namespace BorsukParity.Multi
noncomputable section

variable {E ι : Type*} [Fintype ι] {s n : ℕ}

def count (U : ι → Set E) (x : E) := ∑ i, if x ∈ U i then 1 else 0

theorem labels {U : ι → Set E} {x : E} (h : s ≤ count U x) :
    ∃ e : Fin s ↪ ι, ∀ i, x ∈ U (e i) := by
  have hc : s ≤ Fintype.card {i // x ∈ U i} := by
    rw [Fintype.card_subtype]
    simpa only [count, Finset.sum_boole, Nat.cast_id] using h
  obtain ⟨e⟩ : Nonempty (Fin s ↪ {i // x ∈ U i}) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  exact ⟨⟨fun i => (e i).val, fun _ _ he => e.injective (Subtype.ext he)⟩,
    fun i => (e i).property⟩

variable [MetricSpace E] {X : Set E}

/-- Open classes without diameter pairs need only cover one end of
each diameter chord s times. -/
theorem finish (hX : IsCompact X) (hd : diam X = 1)
    {U : ι → Set E} (ho : ∀ i, IsOpen (U i))
    (hf : ∀ i, ∀ x ∈ U i ∩ X, ∀ y ∈ U i ∩ X, dist x y ≠ 1)
    (hh : ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → s ≤ count U x ∨ s ≤ count U y) :
    CoverBelow X 1 s (Fintype.card ι + s) := by
  let V := ⋃ e : Fin s ↪ ι, ⋂ j, U (e j)
  have hv : IsOpen V := isOpen_iUnion fun e => isOpen_iInter_of_finite fun j => ho (e j)
  have hmem {x : E} (h : s ≤ count U x) : x ∈ V := by
    obtain ⟨e, he⟩ := labels h
    exact mem_iUnion.mpr ⟨e, mem_iInter.mpr he⟩
  have hsmall : diam (X \ V) < 1 := by
    apply diam_lt_of_compact (hX.diff hv) zero_lt_one
    intro x hx y hy
    refine ((dist_le_diam_of_mem hX.isBounded hx.1 hy.1).trans_eq hd).lt_of_ne ?_
    exact fun he => (hh x hx.1 y hy.1 he).elim (fun h => hx.2 (hmem h)) (fun h => hy.2 (hmem h))
  obtain ⟨D, W, hD, hdD, _, hw, hsub, hwd⟩ :=
    compact_thickening_within hX sdiff_subset hsmall
  let J := ι ⊕ Fin s
  let T : J → Set E := Sum.elim U (fun _ => W)
  have ht : ∀ i, IsOpen (T i) := Sum.rec ho (fun _ => hw)
  have ht' : ∀ i, ∀ x ∈ T i ∩ X, ∀ y ∈ T i ∩ X, dist x y ≠ 1 := by
    rintro (i|i)
    · exact hf i
    · intro x hx y hy
      exact ((dist_le_diam_of_mem hD.isBounded (hwd hx) (hwd hy)).trans_lt hdD).ne
  have htall (x) (hx : x ∈ X) : ∃ e : Fin s ↪ J, ∀ i, x ∈ T (e i) := by
    by_cases h : x ∈ V
    · obtain ⟨e,he⟩ := mem_iUnion.mp h
      exact ⟨⟨fun i => Sum.inl (e i), fun _ _ hij => e.injective (Sum.inl.inj hij)⟩,
        mem_iInter.mp he⟩
    · exact ⟨⟨Sum.inr, Sum.inr_injective⟩, fun _ => hsub ⟨hx,h⟩⟩
  let f := Fintype.equivFin J
  have hcover (x) (hx : x ∈ X) :
      ∃ e : Fin s ↪ Fin (Fintype.card J), ∀ i, x ∈ T (f.symm (e i)) := by
    obtain ⟨e, he⟩ := htall x hx
    exact ⟨e.trans f.toEmbedding, fun i => by simpa using he i⟩
  obtain ⟨C, hC, hc⟩ := compact_multishrink (U := T ∘ f.symm) hX
    (fun i => ht _) hcover
  rw [show Fintype.card ι + s = Fintype.card J by simp [J]]
  refine ⟨C, fun i => ⟨(hC i).2.trans inter_subset_left, ?_⟩, hc⟩
  apply diam_lt_of_compact (hC i).1 zero_lt_one
  intro x hx y hy
  obtain ⟨hx₁,hx₂⟩ := (hC i).2 hx
  obtain ⟨hy₁,hy₂⟩ := (hC i).2 hy
  exact ((dist_le_diam_of_mem hX.isBounded hx₁ hy₁).trans_eq hd).lt_of_ne
    (ht' _ _ ⟨hx₂,hx₁⟩ _ ⟨hy₂,hy₁⟩)

def needs (X : Set E) (U : Fin n → Set E) (s j : ℕ) (x y : E) : Prop :=
  x ∈ X ∧ y ∈ X ∧ dist x y = 1 ∧ short s j (count U x) (count U y)

private theorem gain {k i : ℕ} {a b : Fin k → ℕ}
    (h : ∀ j : Fin k, i ≤ j.val → 1 ≤ a j + b j) :
    k ≤ i + (∑ j, a j) + ∑ j, b j := by
  have h₁ : ∑ j : Fin k, (if j.val < i then 1 else 0 : ℕ) ≤ i := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < i then 1 else 0), Finset.sum_boole]
    exact (Finset.card_le_card (show _ ⊆ Finset.range i from
      fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)).trans_eq (Finset.card_range i)
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin k) _ =>
    show 1 ≤ (if j.val < i then 1 else 0) + (a j + b j) by
      split
      · omega
      · exact le_trans (h j (by omega)) (Nat.le_add_left _ _))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, Finset.sum_add_distrib] at h₂
  omega

theorem assemble (hX : IsCompact X) (hd : diam X = 1)
    {U : Fin n → Set E} (ho : ∀ i, IsOpen (U i))
    (hf : ∀ i, ∀ x ∈ U i ∩ X, ∀ y ∈ U i ∩ X, dist x y ≠ 1)
    (m : Fin (2*s-1) → ℕ) (C : ∀ j, Fin (m j) → Set E)
    (hc : ∀ j i, C j i ⊆ X ∧ diam (C j i) < 1)
    (hh : ∀ j x y, needs X U s j.val x y → ∃ i, x ∈ C j i ∨ y ∈ C j i) :
    CoverBelow X 1 s (n + (∑ j, m j) + s) := by
  choose D W hD hdD _ hw hsub hwd using fun j i =>
    compact_thickening_within hX (hc j i).1 (hc j i).2
  let J := Fin n ⊕ (Σ j, Fin (m j))
  let T : J → Set E := Sum.elim U (fun p => W p.1 p.2)
  have he (x : E) : count T x = count U x + ∑ j, count (W j) x := by
    unfold count
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    rfl
  have hm : Fintype.card J = n + ∑ j, m j := by simp [J, Fintype.card_sigma]
  rw [← hm]
  apply finish hX hd (U := T)
  · rintro (i|⟨j,i⟩)
    · exact ho i
    · exact hw j i
  · rintro (i|⟨j,i⟩)
    · exact hf i
    · intro x hx y hy
      exact ((dist_le_diam_of_mem (hD j i).isBounded
        (hwd j i hx) (hwd j i hy)).trans_lt (hdD j i)).ne
  intro x hx y hy hxy
  rw [he, he]
  by_contra! h
  have hgain (j : Fin (2*s-1)) (hj : count U x + count U y ≤ j.val) :
      1 ≤ count (W j) x + count (W j) y := by
    have hcount (z : E) (i : Fin (m j)) (hi : z ∈ C j i) : 1 ≤ count (W j) z := by
      unfold count
      refine le_trans ?_ (Finset.single_le_sum (f := fun l => if z ∈ W j l then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      simp [hsub j i hi]
    obtain ⟨i, hi⟩ := hh j x y ⟨hx, hy, hxy, by omega, by omega, hj⟩
    rcases hi with hi | hi
    · exact (hcount x i hi).trans (Nat.le_add_right _ _)
    · exact (hcount y i hi).trans (Nat.le_add_left _ _)
  have := gain (a := fun j => count (W j) x) (b := fun j => count (W j) y) hgain
  omega

end
end BorsukParity.Multi
