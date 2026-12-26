module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! For a fixed family of patches we can round the masses of the
membership patterns up separately. The additive cost depends only on
the number of patches and disappears in the large multiplicity limit. -/

open Set MeasureTheory

namespace BorsukParity

theorem frequent_sample {U : Type*} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {p : ℝ} {m : ℕ} (A : Fin m → Set U)
    (hA : ∀ j, MeasurableSet (A j)) (hp : 0 < p) (hgood : ∀ j, p ≤ μ.real (A j))
    (s : ℕ) : ∃ w : Fin (⌈(s:ℝ)/p⌉₊ + 2^m) → U,
      ∀ j, ∃ e : Fin s ↪ Fin (⌈(s:ℝ)/p⌉₊ + 2^m), ∀ i, w (e i) ∈ A j := by
  classical
  let T := Finset (Fin m)
  let B (t : T) := {u : U | ∀ j, j ∈ t ↔ u ∈ A j}
  have hm (t : T) : MeasurableSet (B t) := by
    unfold B
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases h : j ∈ t
    · simpa [h] using hA j
    · simp only [h, false_iff]
      exact (hA j).compl
  have hdis : Pairwise (Function.onFun Disjoint B) := by
    intro t t' hne
    exact Set.disjoint_left.mpr fun u hu hu' => hne
      (Finset.ext fun j => (hu j).trans (hu' j).symm)
  have hsum : ∑ t, μ.real (B t) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hdis hm]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  let n (t : T) := ⌈(s:ℝ)/p * μ.real (B t)⌉₊
  let I := Σ t : T, Fin (n t)
  have hcount : Fintype.card I ≤ ⌈(s:ℝ)/p⌉₊ + 2^m := by
    simp only [I, Fintype.card_sigma, Fintype.card_fin]
    have h (t : T) : (n t : ℝ) ≤ (s:ℝ)/p * μ.real (B t) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (by positivity) measureReal_nonneg)).le
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun t _ => h t)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at ht
    have hc : Fintype.card T = 2^m := by simp [T]
    rw [hc] at ht
    have hu := ht.trans (add_le_add_left
      ((mul_le_of_le_one_right (by positivity : 0 ≤ (s:ℝ)/p) hsum).trans (Nat.le_ceil _)) _)
    exact_mod_cast hu
  have hB (i : I) : (B i.1).Nonempty := by
    by_contra! he
    have hz : n i.1 = 0 := by simp [n, he]
    exact (Fin.pos i.2).ne' hz
  choose f hf using hB
  obtain ⟨g⟩ : Nonempty (I ↪ Fin (⌈(s:ℝ)/p⌉₊ + 2^m)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcount)
  let defaultU := Classical.choice (nonempty_of_isProbabilityMeasure μ)
  refine ⟨Function.extend g f (fun _ => defaultU), fun j => ?_⟩
  let J := {t : T // j ∈ t}
  let L := Σ t : J, Fin (n t.val)
  have hs : A j ⊆ ⋃ t : J, B t.val := by
    intro u hu
    let t := Finset.univ.filter (fun k => u ∈ A k)
    have ht (k) : k ∈ t ↔ u ∈ A k := by simp [t]
    exact mem_iUnion.mpr ⟨⟨t, (ht j).mpr hu⟩, ht⟩
  have hj : s ≤ Fintype.card L := by
    simp only [L, Fintype.card_sigma, Fintype.card_fin]
    have hl := (hgood j).trans ((measureReal_mono hs).trans (measureReal_iUnion_fintype_le _))
    have h' := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (s:ℝ)/p)
    rw [div_mul_cancel₀ _ hp.ne', Finset.mul_sum] at h'
    have hu := h'.trans (Finset.sum_le_sum fun t _ => Nat.le_ceil _)
    exact_mod_cast hu
  obtain ⟨e⟩ : Nonempty (Fin s ↪ L) := Function.Embedding.nonempty_of_card_le (by simpa using hj)
  let lift : L ↪ I := Function.Embedding.sigmaMap
    (⟨Subtype.val, Subtype.val_injective⟩ : J ↪ T) (fun t => Function.Embedding.refl _)
  refine ⟨(e.trans lift).trans g, fun i => ?_⟩
  change Function.extend g f _ (g (lift (e i))) ∈ A j
  rw [g.injective.extend_apply]
  exact (hf (lift (e i)) j).mp (e i).1.property

end BorsukParity
