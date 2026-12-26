module

public import BorsukParity.Repairs
public import BorsukParity.Sampling
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! The unpaired bound of §8. A trial fails at a center if each side
has an endpoint which the trial fails to select. The two witnesses
can belong to different chords. The two input measures need not coincide. -/

open Set Metric MeasureTheory BorsukFormal Bornology
open scoped InnerProductSpace

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {c r : ℝ}

/-- A witness that a direction misses some first endpoint of the patch
of chord vectors within distance r of z. -/
def missesSide (X : Set E) (r : ℝ) (w z : E) : Prop :=
  ∃ x y a : X, dist (x : E) (y : E) = 1 ∧ dist ((x : E) - y) z ≤ r ∧
    dist (x : E) (a : E) = diam X ∧ ⟪w, (x : E) - a⟫_ℝ ≤ 0

theorem closed_missesSide {Y : Type*} [TopologicalSpace Y]
    {w z : Y → E} (hX : IsCompact X) (hw : Continuous w) (hz : Continuous z) :
    IsClosed {p | missesSide X r (w p) (z p)} := by
  let : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let K := {p : Y × X × X × X |
    dist (p.2.1 : E) (p.2.2.1 : E) = 1 ∧
    dist ((p.2.1 : E) - p.2.2.1) (z p.1) ≤ r ∧
    dist (p.2.1 : E) (p.2.2.2 : E) = diam X ∧
    ⟪w p.1, (p.2.1 : E) - p.2.2.2⟫_ℝ ≤ 0}
  have hk : IsClosed K := by
    have hp : Continuous (fun p : Y × X × X × X => p.1) := continuous_fst
    have hx : Continuous (fun p : Y × X × X × X => (p.2.1 : E)) := by fun_prop
    have hy : Continuous (fun p : Y × X × X × X => (p.2.2.1 : E)) := by fun_prop
    have ha : Continuous (fun p : Y × X × X × X => (p.2.2.2 : E)) := by fun_prop
    have hi : Continuous (fun p : Y × X × X × X =>
        ⟪w p.1, (p.2.1 : E) - p.2.2.2⟫_ℝ) := (hw.comp hp).inner (hx.sub ha)
    exact (isClosed_eq (hx.dist hy) continuous_const).inter
      ((isClosed_le ((hx.sub hy).dist (hz.comp hp)) continuous_const).inter
      ((isClosed_eq (hx.dist ha) continuous_const).inter
        (isClosed_le hi continuous_const)))
  have he : {p | missesSide X r (w p) (z p)} = Prod.fst '' K := by
    ext p
    constructor
    · rintro ⟨x, y, a, h⟩
      exact ⟨(p, x, y, a), h, rfl⟩
    · rintro ⟨⟨_, x, y, a⟩, h, rfl⟩
      exact ⟨x, y, a, h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace K hk

/-- Trial and cap directions lie on the unit sphere. -/
abbrev Directions (E : Type*) [Norm E] := {u : E // ‖u‖ = 1}

/-- Reversing all chords turns the second side into the first. -/
def badPatch (X : Set E) (c r : ℝ) (w e : Directions E) : Prop :=
  missesSide X r w (c • (e : E)) ∧ missesSide X r w (-(c • (e : E)))

/-- For c = cos θ > 0 and r = sin θ this is the open pair of opposite
θ-caps about a unit vector u, considered as a set of possible centers. -/
def capPair (c r : ℝ) (u : E) : Set (Directions E) :=
  {e | dist u (c • (e : E)) < r ∨ dist (-u) (c • (e : E)) < r}

/-- The distance test for a closed patch is the cosine test for its angle. -/
theorem mem_patch_iff {u e : E} (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hc : 0 < c) (hr : 0 ≤ r) (h : c^2 + r^2 = 1) :
    dist u (c • e) ≤ r ↔ c ≤ ⟪u, e⟫_ℝ := by
  rw [← sq_le_sq₀ dist_nonneg hr, dist_eq_norm, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_pos hc, hu, he]
  conv_rhs => rw [← mul_le_mul_iff_right₀ hc]
  constructor <;> intro hn <;> linarith only [hn, h]

theorem mem_capPair_iff {u : E} {e : Directions E} (hu : ‖u‖ = 1)
    (hc : 0 < c) (hr : 0 ≤ r) (h : c^2 + r^2 = 1) :
    e ∈ capPair c r u ↔ c < |⟪u, (e : E)⟫_ℝ| := by
  have htest {v : E} (hv : ‖v‖ = 1) :
      dist v (c • (e : E)) < r ↔ c < ⟪v, (e : E)⟫_ℝ := by
    rw [← sq_lt_sq₀ dist_nonneg hr, dist_eq_norm, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hc, hv, e.property]
    conv_rhs => rw [← mul_lt_mul_iff_right₀ hc]
    constructor <;> intro hn <;> linarith only [hn, h]
  change dist u (c • (e : E)) < r ∨ dist (-u) (c • (e : E)) < r ↔ _
  rw [htest hu, htest ((norm_neg _).trans hu), inner_neg_left, lt_abs]

private theorem disjoint_capPair {u v : E} (h : 2*r < dist u v)
    (h' : 2*r < dist u (-v)) : Disjoint (capPair c r u) (capPair c r v) := by
  apply Set.disjoint_left.mpr
  intro e hu hv
  have close {a b : E} (ha : dist a (c • (e : E)) < r)
      (hb : dist b (c • (e : E)) < r) : dist a b < 2*r := by
    rw [two_mul]
    exact (dist_triangle_right _ _ _).trans_lt (add_lt_add ha hb)
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact h.not_ge (close hu hv).le
  · exact h'.not_ge (close hu hv).le
  · have he := close hu hv
    rw [← dist_neg_neg u (-v), neg_neg] at h'
    exact h'.not_ge he.le
  · have he := close hu hv
    rw [dist_neg_neg] at he
    exact h.not_ge he.le

theorem miss_of_unselected {x y z w : E} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : dist x y = 1) (h : x ∉ selected X w) (hz : dist (x - y) z < r) :
    missesSide X r w z := by
  unfold selected at h
  simp only [mem_ofPred_eq] at h
  push Not at h
  obtain ⟨a, ha, he, hn⟩ := h
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨a, ha⟩, hxy, hz.le, he, hn⟩

/-- Every open cap pair belonging to an unhit chord consists of bad centers. -/
theorem capPair_unhit {n : ℕ} {w : Fin n → Directions E} {x y : E}
    (h : Unhit X (fun i => (w i : E)) x y) :
    capPair c r (x - y) ⊆ {e | ∀ i, badPatch X c r (w i) e} := by
  obtain ⟨hx, hy, hxy, hm⟩ := h
  intro e he i
  have hx' {z : E} := miss_of_unselected (z := z) (r := r) hx hy hxy (hm i).1
  have hy' {z : E} := miss_of_unselected (z := z) (r := r) hy hx ((dist_comm y x).trans hxy) (hm i).2
  rcases he with he | he
  · exact ⟨hx' he, hy' (by rw [← neg_sub x y, dist_neg_neg]; exact he)⟩
  · rw [neg_sub] at he
    exact ⟨hy' he, hx' (by rw [← neg_sub y x, dist_neg_neg]; exact he)⟩

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ ν : Measure (Directions E)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {P C : ℝ}

omit [SecondCountableTopology E] in
/-- Pack any family of chords whose cap pairs lie in one set of centers. -/
theorem packing_of_caps {R : E → E → Prop} {Z : Set (Directions E)} {b : ℝ}
    (hC : 0 < C) (hcap : ∀ u : E, ‖u‖ = 1 → C ≤ ν.real (capPair c r u))
    (hR : ∀ x y, R x y → dist x y = 1)
    (hZ : ∀ x y, R x y → capPair c r (x-y) ⊆ Z) (hb : ν.real Z ≤ b) :
    PackingBound R r ⌊b / C⌋₊ := by
  intro m x y hu hs
  let A := fun i => capPair c r (x i - y i)
  have hdis : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    apply disjoint_capPair (hs i j hij).1
    rw [neg_sub]
    exact (hs i j hij).2
  have hm (i) : MeasurableSet (A i) := by
    apply IsOpen.measurableSet
    have he : Continuous (fun e : Directions E => c • (e : E)) := by fun_prop
    exact (isOpen_lt (continuous_const.dist he) continuous_const).union
      (isOpen_lt (continuous_const.dist he) continuous_const)
  have hsub : (⋃ i, A i) ⊆ Z :=
    iUnion_subset fun i => hZ _ _ (hu i)
  apply Nat.le_floor
  rw [le_div_iff₀ hC]
  calc
    (m : ℝ) * C = ∑ _i : Fin m, C := by simp
    _ ≤ ∑ i, ν.real (A i) := Finset.sum_le_sum fun i _ =>
      hcap _ (by rw [← dist_eq_norm]; exact hR _ _ (hu i))
    _ = ν.real (⋃ i, A i) := (measureReal_iUnion_fintype hdis hm).symm
    _ ≤ b := (measureReal_mono hsub).trans hb

/-- Average over samples, then count disjoint pairs of caps around
separated unhit chords. The same sample works for either repair rule. -/
theorem packing_of_patch_probability (hX : IsCompact X)
    (hp : 0 ≤ P) (hp' : P ≤ 1) (hC : 0 < C)
    (hgood : ∀ e, μ.real {w | badPatch X c r w e} ≤ 1 - P)
    (hcap : ∀ u : E, ‖u‖ = 1 → C ≤ ν.real (capPair c r u)) (n : ℕ) :
    ∃ w : Fin n → E, UnhitPackingBound X w r ⌊(1-P)^n / C⌋₊ := by
  have hb : IsClosed {p : Directions E × Directions E | badPatch X c r p.1 p.2} := by
    have hw : Continuous (fun p : Directions E × Directions E => (p.1 : E)) := by fun_prop
    have he : Continuous (fun p : Directions E × Directions E => c • (p.2 : E)) := by fun_prop
    exact (closed_missesSide hX hw he).inter (closed_missesSide hX hw he.neg)
  obtain ⟨w, hw⟩ := exists_sample_bound (ν := ν) (badPatch X c r) hb.measurableSet hp hp' hgood n
  exact ⟨fun i => (w i : E), packing_of_caps hC hcap
    (R := Unhit X (fun i => (w i : E))) (fun _ _ h => h.2.2.1)
    (fun _ _ h => capPair_unhit (w := w) h) hw⟩

/-- From the two single-cap probability inputs to an actual strict partition.
This gives the bound without the additional pairing of repair pieces. -/
theorem partition_of_patch_probability (hX : IsCompact X) (hd : diam X = 1)
    (hr : 0 < r) (hr' : r < 1/4) (hp : 0 ≤ P) (hp' : P ≤ 1) (hC : 0 < C)
    (hgood : ∀ e, μ.real {w | badPatch X c r w e} ≤ 1 - P)
    (hcap : ∀ u : E, ‖u‖ = 1 → C ≤ ν.real (capPair c r u)) (n : ℕ) :
    StrictPartition X (n + ⌊(1-P)^n / C⌋₊ + 1) := by
  obtain ⟨w, hw⟩ := packing_of_patch_probability hX hp hp' hC hgood hcap n
  exact partition_of_unhit_packing hX hd hr hr' hw

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Pass from normalized strict partitions to arbitrary bounded sets. -/
theorem partition_of_normalized_partition [ProperSpace E] {n : ℕ}
    (h : ∀ K : Set E, IsCompact K → diam K = 1 → StrictPartition K n)
    (hb : IsBounded X) (hpos : 0 < diam X) : StrictPartition X n := by
  refine partition_of_normalized ?_ hb hpos
  intro K hK hd
  obtain ⟨A, -, hA, hu⟩ := h K hK hd
  have hs (i) : closure (A i) ⊆ K :=
    closure_minimal (hu ▸ subset_iUnion A i) hK.isClosed
  refine ⟨fun i => closure (A i), fun i => ⟨?_, ?_⟩, Subset.antisymm (iUnion_subset hs) ?_⟩
  · exact hK.of_isClosed_subset isClosed_closure (hs i)
  · rw [diam_closure]
    exact (hA i).trans_eq hd
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hu.symm ▸ hx : x ∈ ⋃ i, A i)
    exact mem_iUnion.mpr ⟨i, subset_closure hi⟩

/-- A uniform single-trial bound for normalized compact sets yields the
same count on every bounded set of positive diameter. -/
theorem borsuk_of_patch_probability [ProperSpace E]
    (hr : 0 < r) (hr' : r < 1/4) (hp : 0 ≤ P) (hp' : P ≤ 1) (hC : 0 < C)
    (hgood : ∀ K : Set E, IsCompact K → diam K = 1 →
      ∀ e, μ.real {w | badPatch K c r w e} ≤ 1 - P)
    (hcap : ∀ u : E, ‖u‖ = 1 → C ≤ ν.real (capPair c r u))
    (n : ℕ) (hb : IsBounded X) (hpos : 0 < diam X) :
    StrictPartition X (n + ⌊(1-P)^n / C⌋₊ + 1) := by
  exact partition_of_normalized_partition
    (fun K hK hd => partition_of_patch_probability hK hd hr hr' hp hp' hC (hgood K hK hd) hcap n)
    hb hpos

end BorsukParity
