module

public import BorsukParity.Multiplicity
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The contraction principle of §§24 and 26. Pulling covers back to a
common domain avoids choosing representatives of points in either image. -/

open Set Metric Bornology BorsukFormal

namespace BorsukParity

section Transfer

variable {X E F : Type*} [TopologicalSpace X] [MetricSpace E] [MetricSpace F]
  {Z : Set X} {f : X → E} {g : X → F} {s n : ℕ}

/-- If every pair attaining the diameter in the second image also attains
it in the first, a strict cover transfers from the first to the second.
Closing each class in the first image before pulling it back ensures compactness. -/
theorem StrictMultiCover.transfer (h : StrictMultiCover (f '' Z) s n)
    (hZ : IsCompact Z) (hf : Continuous f) (hg : Continuous g)
    (hpos : 0 < diam (g '' Z))
    (hpair : ∀ x ∈ Z, ∀ y ∈ Z, dist (g x) (g y) = diam (g '' Z) →
      dist (f x) (f y) = diam (f '' Z)) : StrictMultiCover (g '' Z) s n := by
  obtain ⟨C, hC, hc⟩ := h
  let A := fun i => Z ∩ f ⁻¹' closure (C i)
  have hA (i) : IsCompact (A i) := hZ.inter_right (isClosed_closure.preimage hf)
  refine ⟨fun i => g '' A i, fun i => ⟨image_mono inter_subset_left, ?_⟩, ?_⟩
  · apply diam_lt_of_compact ((hA i).image hg) hpos
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    apply (dist_le_diam_of_mem (hZ.image hg).isBounded
      (mem_image_of_mem g hx.1) (mem_image_of_mem g hy.1)).lt_of_ne
    intro he
    have hb := ((hZ.image hf).isBounded.subset (hC i).1).closure
    have hle := dist_le_diam_of_mem hb (show f x ∈ closure (C i) from hx.2)
      (show f y ∈ closure (C i) from hy.2)
    rw [diam_closure, hpair x hx.1 y hy.1 he] at hle
    exact (hC i).2.not_ge hle
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, he⟩ := hc (f x) (mem_image_of_mem f hx)
    exact ⟨e, fun j => ⟨x, ⟨hx, subset_closure (he j)⟩, rfl⟩⟩

end Transfer

section Linear

open ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
  {Z : Set E} {T : E →L[ℝ] F} {s n : ℕ}

/-- The subspace W = ker(I − T* T). -/
noncomputable def equalitySpace (T : E →L[ℝ] F) : Submodule ℝ E :=
  (ContinuousLinearMap.id ℝ E - (adjoint T).comp T).ker

omit [CompleteSpace E] [CompleteSpace F] in
private theorem apply_le (hT : ‖T‖ ≤ 1) (x : E) : ‖T x‖ ≤ ‖x‖ :=
  (T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hT)

/-- Equality in the norm inequality is equivalent to membership in W.
The adjoint is also a contraction, so the squared distance from T*Tx to x
vanishes whenever the two original norms agree. -/
theorem mem_equalitySpace_iff (hT : ‖T‖ ≤ 1) (x : E) :
    x ∈ equalitySpace T ↔ ‖T x‖ = ‖x‖ := by
  change x - adjoint T (T x) = 0 ↔ _
  rw [sub_eq_zero]
  have hA : ‖adjoint T‖ ≤ 1 := (adjoint.norm_map T).trans_le hT
  have hle := apply_le hA (T x)
  constructor
  · intro h
    exact le_antisymm (apply_le hT x) ((congrArg norm h).trans_le hle)
  · intro he
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hd := norm_sub_sq_real x (adjoint T (T x))
    rw [adjoint_inner_right, real_inner_self_eq_norm_sq] at hd
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith only [hd, hsq, congrArg (fun r : ℝ => r ^ 2) he]

variable [(equalitySpace T).HasOrthogonalProjection]

/-- Both images retain exactly the same original diameter pairs. -/
private theorem contraction_pairs (hT : ‖T‖ ≤ 1) {x y : E} {D : ℝ}
    (hd : dist x y ≤ D) :
    dist (T x) (T y) = D ↔
      dist ((equalitySpace T).starProjection x) ((equalitySpace T).starProjection y) = D := by
  rw [dist_eq_norm] at hd
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
  have ht := apply_le hT (x - y)
  have hp := (equalitySpace T).norm_starProjection_apply_le (x - y)
  have he := (mem_equalitySpace_iff hT (x - y)).symm.trans
    ((equalitySpace T).mem_iff_norm_starProjection (x - y))
  constructor
  · intro h
    have hf := le_antisymm ht (hd.trans_eq h.symm)
    exact (he.mp hf).trans (hf.symm.trans h)
  · intro h
    have hf := le_antisymm hp (hd.trans_eq h.symm)
    exact (he.mpr hf).trans (hf.symm.trans h)

/-- A contraction has the original diameter whenever the projection onto
its equality subspace does. -/
theorem contraction_diam (hT : ‖T‖ ≤ 1) (hZ : IsCompact Z) (hpos : 0 < diam Z)
    (hd : diam ((equalitySpace T).starProjection '' Z) = diam Z) :
    diam (T '' Z) = diam Z := by
  apply le_antisymm
  · apply diam_le_of_forall_dist_le hpos.le
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm, ← map_sub]
    exact (apply_le hT _).trans (dist_eq_norm x y ▸ dist_le_diam_of_mem hZ.isBounded hx hy)
  · have hne : Z.Nonempty := by
      rcases Z.eq_empty_or_nonempty with rfl | h
      · simp [diam_empty] at hpos
      · exact h
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ :=
      exists_dist_eq_diam_of_isCompact (hZ.image (equalitySpace T).starProjection.continuous)
        (hne.image _)
    have he := (contraction_pairs hT (dist_le_diam_of_mem hZ.isBounded hx hy)).mpr
      (hxy.trans hd)
    exact he.symm.trans_le (dist_le_diam_of_mem (hZ.image T.continuous).isBounded
      (mem_image_of_mem T hx) (mem_image_of_mem T hy))

theorem strictMultiCover_contraction_iff (hT : ‖T‖ ≤ 1) (hZ : IsCompact Z)
    (hpos : 0 < diam Z) (hd : diam ((equalitySpace T).starProjection '' Z) = diam Z) :
    StrictMultiCover (T '' Z) s n ↔
      StrictMultiCover ((equalitySpace T).starProjection '' Z) s n := by
  have ht := contraction_diam hT hZ hpos hd
  have hp := (equalitySpace T).starProjection.continuous
  constructor
  · intro h
    apply h.transfer hZ T.continuous hp (hpos.trans_eq hd.symm)
    intro x hx y hy
    rw [hd, ht]
    exact (contraction_pairs hT (dist_le_diam_of_mem hZ.isBounded hx hy)).mpr
  · intro h
    apply h.transfer hZ hp T.continuous (hpos.trans_eq ht.symm)
    intro x hx y hy
    rw [hd, ht]
    exact (contraction_pairs hT (dist_le_diam_of_mem hZ.isBounded hx hy)).mp

theorem strictPartition_contraction_iff (hT : ‖T‖ ≤ 1) (hZ : IsCompact Z)
    (hpos : 0 < diam Z) (hd : diam ((equalitySpace T).starProjection '' Z) = diam Z) :
    StrictPartition (T '' Z) n ↔
      StrictPartition ((equalitySpace T).starProjection '' Z) n := by
  rw [← strictMultiCover_one_iff (hZ.image T.continuous).isBounded,
    ← strictMultiCover_one_iff (hZ.image (equalitySpace T).starProjection.continuous).isBounded,
    strictMultiCover_contraction_iff hT hZ hpos hd]

end Linear

end BorsukParity
