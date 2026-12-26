module

public import BorsukParity.ProjectionDiameter

@[expose] public section

/-! The low-dimensional cases of §24. The centered complex projectors
lie in the ball of squared radius 2/3. In a plane, a suitable cap of
that ball and the two halves of its complement give three strict pieces
at diameter √2. -/

open Set Metric InnerProductSpace BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity.ProjectorModel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {C : Set E} {p : V → E} {W : Submodule ℝ E}

/-- Split a line segment at the midpoint. -/
theorem line_partition (hc : IsCompact C) (hp : 0 < diam C)
    (hsub : C ⊆ W) (hw : Module.finrank ℝ W = 1) : StrictPartition C 2 := by
  let b : OrthonormalBasis (Fin 1) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hw)
  let f (x : E) := ⟪x, (b 0 : E)⟫_ℝ
  have hf : Continuous f := continuous_id.inner continuous_const
  have he (x : E) (hx : x ∈ C) (y : E) (hy : y ∈ C) : dist x y = |f x - f y| := by
    let z : W := ⟨x-y, W.sub_mem (hsub hx) (hsub hy)⟩
    have h := b.sum_inner_mul_inner z z
    rw [Fin.sum_univ_one, real_inner_self_eq_norm_sq, real_inner_comm z (b 0)] at h
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs]
    unfold f
    rw [← inner_sub_left, sq (⟪x-y,(b 0:E)⟫_ℝ)]
    exact h.symm
  have hn : C.Nonempty := by
    by_contra! he
    simp [he] at hp
  obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn hn hf.continuousOn
  let m := f a + diam C / 2
  have hf' (x : E) (hx : x ∈ C) : f a ≤ f x ∧ f x ≤ f a + diam C := by
    have h := dist_le_diam_of_mem hc.isBounded hx ha
    rw [he x hx a ha] at h
    exact ⟨hmin hx, by linarith [(abs_le.mp h).2]⟩
  let A := C ∩ {x | f x ≤ m}
  let B := C ∩ {x | m ≤ f x}
  have hA : IsCompact A := hc.inter_right (isClosed_le hf continuous_const)
  have hB : IsCompact B := hc.inter_right (isClosed_le continuous_const hf)
  have hda : diam A < diam C := by
    apply diam_lt_of_compact hA hp
    rintro x ⟨hx,hxm⟩ y ⟨hy,hym⟩
    rw [he x hx y hy, abs_lt]
    change f x ≤ f a + diam C / 2 at hxm
    change f y ≤ f a + diam C / 2 at hym
    constructor <;> linarith [(hf' x hx).1, (hf' y hy).1]
  have hdb : diam B < diam C := by
    apply diam_lt_of_compact hB hp
    rintro x ⟨hx,hxm⟩ y ⟨hy,hym⟩
    rw [he x hx y hy, abs_lt]
    change f a + diam C / 2 ≤ f x at hxm
    change f a + diam C / 2 ≤ f y at hym
    constructor <;> linarith [(hf' x hx).2, (hf' y hy).2]
  apply CompactCover.partition
  refine ⟨![A,B], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hA,hda⟩
    · exact ⟨hB,hdb⟩
  · ext x
    simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h => h.elim And.left And.left,
      fun hx => (le_total (f x) m).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)⟩

/-- The two coordinates are scaled by √2. Choose the sign of the
first coordinate so its maximum is at most one. -/
private theorem plane_coordinates (hc : IsCompact C) (hd : diam C ^ 2 = 2)
    (hsub : C ⊆ W) (hw : Module.finrank ℝ W = 2) :
    ∃ u v : E → ℝ, Continuous u ∧ Continuous v ∧ (∀ x ∈ C, u x ≤ 1) ∧
      ∀ x ∈ C, ∀ y ∈ C, u x * u y + v x * v y = 2 * ⟪x,y⟫_ℝ := by
  let b : OrthonormalBasis (Fin 2) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hw)
  let f (i : Fin 2) (x : E) := Real.sqrt 2 * ⟪x, (b i : E)⟫_ℝ
  have hf (i) : Continuous (f i) := continuous_const.mul (continuous_id.inner continuous_const)
  have he (x : E) (hx : x ∈ C) (y : E) (hy : y ∈ C) :
      f 0 x * f 0 y + f 1 x * f 1 y = 2 * ⟪x,y⟫_ℝ := by
    let z : W := ⟨x,hsub hx⟩
    let t : W := ⟨y,hsub hy⟩
    have h := b.sum_inner_mul_inner z t
    rw [Fin.sum_univ_two, real_inner_comm t (b 0), real_inner_comm t (b 1)] at h
    change ⟪x, (b 0 : E)⟫_ℝ * ⟪y, (b 0 : E)⟫_ℝ +
      ⟪x, (b 1 : E)⟫_ℝ * ⟪y, (b 1 : E)⟫_ℝ = ⟪x,y⟫_ℝ at h
    unfold f
    rw [mul_mul_mul_comm (Real.sqrt _), mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _),
      ← pow_two, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), ← mul_add, h]
  by_cases hmax : ∀ x ∈ C, f 0 x ≤ 1
  · exact ⟨f 0,f 1,hf _,hf _,hmax,he⟩
  push Not at hmax
  obtain ⟨x,hx,hx'⟩ := hmax
  refine ⟨fun y => -(f 0 y), f 1, (hf _).neg, hf _, ?_, ?_⟩
  · intro y hy
    have hxy := he x hx y hy
    have hxx := he x hx x hx
    have hyy := he y hy y hy
    rw [real_inner_self_eq_norm_sq] at hxx hyy
    have hle := pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hc.isBounded hx hy) 2
    rw [hd, dist_eq_norm, norm_sub_sq_real] at hle
    have hs : (f 0 x - f 0 y)^2 ≤ 2^2 := by
      linarith [sq_nonneg (f 1 x - f 1 y)]
    linarith [le_of_sq_le_sq hs (by norm_num)]
  · intro y hy z hz
    rw [neg_mul_neg]
    exact he y hy z hz

/-- A cap cut at −3/5 in the scaled coordinates has small diameter.
The remaining two pieces are separated by the sign of v. -/
theorem plane_partition (hc : IsCompact C) (hd : diam C ^ 2 = 2)
    (hsub : C ⊆ W) (hw : Module.finrank ℝ W = 2)
    (hr : ∀ x ∈ C, ‖x‖ ^ 2 ≤ 2/3) : StrictPartition C 3 := by
  obtain ⟨u,v,hu,hv,hmax,he⟩ := plane_coordinates hc hd hsub hw
  have hp : 0 < diam C := by nlinarith [diam_nonneg (s := C)]
  have hdist (x : E) (hx : x ∈ C) (y : E) (hy : y ∈ C)
      (hgt : -(2/3) < u x * u y + v x * v y) : dist x y < diam C := by
    apply (sq_lt_sq₀ dist_nonneg hp.le).mp
    rw [hd, dist_eq_norm, norm_sub_sq_real]
    linarith [he x hx y hy, hr x hx, hr y hy]
  let A := C ∩ {x | u x ≤ -(3/5)}
  let B := (C ∩ {x | -(3/5) ≤ u x}) ∩ {x | 0 ≤ v x}
  let F := (C ∩ {x | -(3/5) ≤ u x}) ∩ {x | v x ≤ 0}
  have hA : IsCompact A := hc.inter_right (isClosed_le hu continuous_const)
  have hB : IsCompact B := (hc.inter_right (isClosed_le continuous_const hu)).inter_right
    (isClosed_le continuous_const hv)
  have hF : IsCompact F := (hc.inter_right (isClosed_le continuous_const hu)).inter_right
    (isClosed_le hv continuous_const)
  have hcap (x : E) (hx : x ∈ C) (hux : u x ≤ -(3/5)) : (v x)^2 ≤ 4/3 - (3/5)^2 := by
    have h := he x hx x hx
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [hr x hx]
  have hda : diam A < diam C := by
    apply diam_lt_of_compact hA hp
    rintro x ⟨hx,hux⟩ y ⟨hy,huy⟩
    apply hdist x hx y hy
    change u x ≤ -(3/5) at hux
    change u y ≤ -(3/5) at huy
    linarith [hcap x hx hux, hcap y hy huy, sq_nonneg (v x + v y),
      mul_nonneg (sub_nonneg.mpr hux) (sub_nonneg.mpr huy)]
  have hrest (x : E) (hx : x ∈ C) (hux : -(3/5) ≤ u x)
      (y : E) (hy : y ∈ C) (huy : -(3/5) ≤ u y) (hvy : 0 ≤ v x * v y) :
      dist x y < diam C := by
    apply hdist x hx y hy
    rcases le_total (u y) 0 with hn | hn
    · linarith [mul_le_mul_of_nonpos_right (hmax x hx) hn]
    · linarith [mul_le_mul_of_nonneg_right hux hn, hmax y hy]
  have hdb : diam B < diam C := by
    apply diam_lt_of_compact hB hp
    rintro x ⟨⟨hx,hux⟩,hvx⟩ y ⟨⟨hy,huy⟩,hvy⟩
    exact hrest x hx hux y hy huy (mul_nonneg hvx hvy)
  have hdf : diam F < diam C := by
    apply diam_lt_of_compact hF hp
    rintro x ⟨⟨hx,hux⟩,hvx⟩ y ⟨⟨hy,huy⟩,hvy⟩
    exact hrest x hx hux y hy huy (mul_nonneg_of_nonpos_of_nonpos hvx hvy)
  apply CompactCover.partition
  refine ⟨![A,B,F], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hA,hda⟩
    · exact ⟨hB,hdb⟩
    · exact ⟨hF,hdf⟩
  · apply Subset.antisymm
    · apply iUnion_subset
      intro i
      fin_cases i
      · exact inter_subset_left
      · exact inter_subset_left.trans inter_subset_left
      · exact inter_subset_left.trans inter_subset_left
    intro x hx
    apply mem_iUnion.mpr
    rcases le_total (u x) (-(3/5)) with hl | hl
    · exact ⟨0,hx,hl⟩
    rcases le_total 0 (v x) with hr | hr
    · exact ⟨1,⟨hx,hl⟩,hr⟩
    · exact ⟨2,⟨hx,hl⟩,hr⟩

/-- The dimension plus one upper bound for every plane projection. -/
theorem plane_projection (h : ProjectorModel p) (hw : Module.finrank ℝ W = 2) :
    StrictPartition (W.starProjection '' (p '' sphere (0 : V) 1)) 3 := by
  refine plane_partition (h.compact.image W.starProjection.continuous)
    (h.projection_diam_sq hw.ge) ?_ hw ?_
  · rintro _ ⟨x,_,rfl⟩
    exact W.starProjection_apply_mem _
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le _) 2).trans_eq
    (h.norm_sq (by simpa using hx))

/-- The projected set affinely spans the whole retained subspace. -/
theorem projection_span (h : ProjectorModel p) (W : Submodule ℝ E) :
    vectorSpan ℝ (W.starProjection '' (p '' sphere (0 : V) 1)) = W := by
  have he : vectorSpan ℝ (W.starProjection '' (p '' sphere (0 : V) 1)) =
      LinearMap.range W.starProjection.toLinearMap := by
    have hh := h.vectorSpan_image W.starProjection.toLinearMap 0
    simp only [add_zero] at hh
    exact hh
  exact he.trans W.range_starProjection

theorem projection_pos (h : ProjectorModel p) (hw : 0 < Module.finrank ℝ W) :
    0 < diam (W.starProjection '' (p '' sphere (0 : V) 1)) := by
  refine Metric.diam_pos ?_ (h.compact.image W.starProjection.continuous).isBounded
  by_contra he
  have hz := (vectorSpan_eq_bot_iff_subsingleton ℝ).mpr (Set.not_nontrivial_iff.mp he)
  rw [h.projection_span] at hz
  rw [hz] at hw
  simp at hw

/-- Every line projection, whether it preserves the diameter or not. -/
theorem line_projection (h : ProjectorModel p) (hw : Module.finrank ℝ W = 1) :
    StrictPartition (W.starProjection '' (p '' sphere (0 : V) 1)) 2 := by
  refine line_partition (h.compact.image W.starProjection.continuous)
    (h.projection_pos (by omega)) ?_ hw
  rintro _ ⟨x,_,rfl⟩
  exact W.starProjection_apply_mem _

/-- For the projection hypothesis in §25, only ranks at least three remain. -/
theorem projectionBound_iff (h : ProjectorModel p) :
    ProjectionBound (p '' sphere (0 : V) 1) ↔
      ∀ W : Submodule ℝ E, 3 ≤ Module.finrank ℝ W →
        StrictPartition (W.starProjection '' (p '' sphere (0 : V) 1))
          (Module.finrank ℝ W + 1) := by
  constructor
  · exact fun hp W hw => hp W (h.projection_diam (by omega))
  intro hp W hD
  by_cases h3 : 3 ≤ Module.finrank ℝ W
  · exact hp W h3
  by_cases h2 : Module.finrank ℝ W = 2
  · rw [h2]
    exact h.plane_projection h2
  by_cases h1 : Module.finrank ℝ W = 1
  · rw [h1]
    exact h.line_projection h1
  have hz := Submodule.finrank_eq_zero.mp (show Module.finrank ℝ W = 0 by omega)
  have he : (W.starProjection '' (p '' sphere (0 : V) 1)).Subsingleton := by
    rw [← vectorSpan_eq_bot_iff_subsingleton ℝ, h.projection_span]
    exact hz
  have hh := diam_subsingleton he
  rw [hD] at hh
  have hd := h.diam_sq
  simp [hh] at hd

end BorsukParity.ProjectorModel
