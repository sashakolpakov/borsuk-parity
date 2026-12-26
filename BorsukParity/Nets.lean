module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Tactic.Linarith

@[expose] public section

open Metric Set MeasureTheory
open scoped NNReal

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Set E} {r : ℝ}

private theorem separated_card {T : Set E} [Fintype T] (hr : 0 < r)
    (hsep : ∀ x y : T, x ≠ y → r < dist (x : E) (y : E))
    (a : E) (ha : ∀ x : T, dist (x : E) a ≤ 1) :
    (Fintype.card T : ℝ) ≤ (1 + 2/r) ^ Module.finrank ℝ E := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let B (x : T) := closedBall (x : E) (r/2)
  have hdis : Pairwise (Function.onFun Disjoint B) := by
    intro x y hxy
    apply Set.disjoint_left.mpr
    intro z hx hy
    exact (hsep x y hxy).not_ge (by
      linarith only [mem_closedBall.mp hx, mem_closedBall.mp hy,
        dist_triangle_left (x : E) (y : E) z])
  have hsub : (⋃ x, B x) ⊆ closedBall a (r/2 + 1) := by
    refine iUnion_subset fun x z hz => mem_closedBall.mpr ?_
    exact (dist_triangle z x a).trans (add_le_add (mem_closedBall.mp hz) (ha x))
  have hs := measureReal_mono (μ := μ) hsub measure_closedBall_lt_top.ne
  rw [measureReal_iUnion_fintype hdis (fun _ => measurableSet_closedBall)
    (fun _ => measure_closedBall_lt_top.ne)] at hs
  have hhalf : 0 < r / 2 := half_pos hr
  simp only [B, Measure.addHaar_real_closedBall' μ _ hhalf.le,
    Measure.addHaar_real_closedBall' μ _ (add_nonneg hhalf.le zero_le_one),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hvol : 0 < μ.real (closedBall 0 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  rw [← mul_assoc] at hs
  have heq : 1 + 2 / r = (r/2 + 1) / (r/2) := by
    rw [add_div, div_self hhalf.ne', div_div_eq_mul_div, one_mul]
  rw [heq, div_pow, le_div_iff₀ (pow_pos hhalf _)]
  exact (mul_le_mul_iff_left₀ hvol).mp hs

/-- A compact set of diameter one in d dimensions has a net of size at most
(1 + 2/r)^d with centers in the set. The disjoint closed half-balls give
the count without a boundary correction. -/
theorem unit_diameter_net (hX : IsCompact X) (hd : diam X = 1) (hr : 0 < r) :
    ∃ m : ℕ, (m : ℝ) ≤ (1 + 2/r) ^ Module.finrank ℝ E ∧
      ∃ z : Fin m → E, (∀ i, z i ∈ X) ∧ ∀ x ∈ X, ∃ i, dist x (z i) ≤ r := by
  classical
  let ε : ℝ≥0 := ⟨r, hr.le⟩
  have hε : 0 < ε := hr
  obtain ⟨C, _, hf, hc⟩ := exists_finite_isCover_of_isCompact (half_pos hε).ne' hX
  have hp : packingNumber ε X ≠ ⊤ := by
    have hu := (packingNumber_two_mul_le_externalCoveringNumber (ε/2) X).trans
      hc.externalCoveringNumber_le_encard
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0)] at hu
    exact (hu.trans_lt hf.encard_lt_top).ne
  let T := maximalSeparatedSet ε X
  have hs : T ⊆ X := maximalSeparatedSet_subset
  have hfin : T.Finite := encard_ne_top_iff.mp ((encard_maximalSeparatedSet hp).trans_ne hp)
  let := hfin.fintype
  let e := (Fintype.equivFin T).symm
  obtain ⟨a, ha⟩ : X.Nonempty := by
    by_contra! h
    simp [h] at hd
  have hsep (x y : T) (h : x ≠ y) : r < dist (x : E) (y : E) := by
    have he : (ε : ENNReal) < edist (x : E) (y : E) :=
      isSeparated_maximalSeparatedSet x.property y.property (mt Subtype.ext h)
    rw [← ENNReal.ofReal_coe_nnreal, edist_dist] at he
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp he).1
  refine ⟨Fintype.card T, separated_card hr hsep a
    (fun x => (dist_le_diam_of_mem hX.isBounded (hs x.property) ha).trans_eq hd),
    fun i => (e i : E), fun i => hs (e i).property, ?_⟩
  intro x hx
  have h := (isCover_maximalSeparatedSet hp).subset_iUnion_closedBall hx
  obtain ⟨y, hy⟩ := mem_iUnion.mp h
  obtain ⟨hyt, hxy⟩ := mem_iUnion.mp hy
  refine ⟨e.symm ⟨y, hyt⟩, ?_⟩
  dsimp only
  rw [e.apply_symm_apply]
  exact mem_closedBall.mp hxy

end BorsukParity
