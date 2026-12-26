module

public import BorsukParity.AffineSix

@[expose] public section

/-! Rank bounds in §26. At a line whose retained norm is strictly between
zero and its maximum, every nonzero balanced direction has a nonzero
component tangent to the projective plane. Evaluation thus embeds the
balanced subspace into a complex two-plane over the reals. -/

open Set Metric BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity.ProjectorModel

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ G] {T : E →ₗ[ℝ] G} {D : ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {p : V → E} {W : Submodule ℝ E}

omit [FiniteDimensional ℝ G] in
/-- A direction of negative defect prevents the kernel from mapping
onto the full range. -/
theorem affine_loss_kernel_lt (hD : 0 < D)
    (hloss : D < Real.sqrt 2 * ‖T.toContinuousLinearMap‖) :
    Module.finrank ℝ (LinearMap.ker (projectorDefect T.rangeRestrict (D^2/2))) <
      Module.finrank ℝ (LinearMap.range T) := by
  let R := T.rangeRestrict
  let K := LinearMap.ker (projectorDefect R (D^2/2))
  have hd : 0 < D^2/2 := by positivity
  have he (u : K) (v : E) : ⟪R u,R v⟫_ℝ = (D^2/2)*⟪(u:E),v⟫_ℝ := by
    have hu := u.property
    change (D^2/2) • (u:E) - LinearMap.adjoint R (R u) = 0 at hu
    rw [← LinearMap.adjoint_inner_left,← sub_eq_zero.mp hu,real_inner_smul_left]
  let L := R.comp K.subtype
  have hi : Function.Injective L := by
    intro x y hxy
    have hz := he (x-y) ((x:E)-y)
    change R x = R y at hxy
    change ⟪R ((x:E)-y),R ((x:E)-y)⟫_ℝ = (D^2/2)*⟪(x:E)-y,(x:E)-y⟫_ℝ at hz
    rw [map_sub,hxy,sub_self,inner_zero_left] at hz
    exact Subtype.ext (sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
      ((mul_eq_zero.mp hz.symm).resolve_left hd.ne')))
  apply lt_of_le_of_ne (projector_kernel_finrank_le R hd)
  intro heq
  obtain ⟨v,hv⟩ := negative_defect hD hloss
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hi (R v)
  change R u = R v at hu
  change D^2/2 * ‖v‖^2 < ‖R v‖^2 at hv
  have h1 := he u v
  have h2 := he u u
  rw [hu,real_inner_self_eq_norm_sq] at h1
  rw [hu,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h2
  have hn := mul_nonneg hd.le (sq_nonneg ‖(u:E)-v‖)
  rw [norm_sub_sq_real] at hn
  linarith only [h1,h2,hv,hn]

omit [FiniteDimensional ℂ V] in
private theorem equal_by_scores (A B : V →ₗ[ℂ] V)
    (he : ∀ x, ‖x‖ = 1 → ⟪A x,x⟫_ℂ = ⟪B x,x⟫_ℂ) : A = B := by
  apply (ext_inner_map A B).mp
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_ne_zero_iff.mpr hx
  let y := (‖x‖:ℂ)⁻¹ • x
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]
  have hs : (‖x‖:ℂ) • y = x := smul_inv_smul₀ (by exact_mod_cast hn) _
  conv_lhs => rw [← hs]
  conv_rhs => rw [← hs]
  simp only [map_smul,inner_smul_left,inner_smul_right,he y hy]

omit [FiniteDimensional ℝ E] in
private theorem operator_map (h : ProjectorModel p) :
    ∃ M : E →ₗ[ℝ] (V →ₗ[ℂ] V), ∀ x, ‖x‖ = 1 → M (p x) = Q x := by
  have hr (u : E) : ∃ A : V →ₗ[ℂ] V, ∀ x, ‖x‖ = 1 → ⟪A x,x⟫_ℂ = (⟪u,p x⟫_ℝ:ℂ) := by
    have hu : u ∈ Submodule.span ℝ (p '' sphere (0 : V) 1) := h.full.symm ▸ Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨z,hz,rfl⟩ := hz
      have hz' : ‖z‖ = 1 := by simpa using hz
      exact ⟨Q z, fun x hx => by rw [(Q_props h.dim hz').2.2 _ hx,h.gram z hz' x hx]⟩
    | zero => exact ⟨0,by simp⟩
    | add _ _ _ _ hv hw =>
      obtain ⟨A,hA⟩ := hv
      obtain ⟨B,hB⟩ := hw
      exact ⟨A+B,fun x hx => by
        rw [LinearMap.add_apply,inner_add_left,hA x hx,hB x hx,inner_add_left,Complex.ofReal_add]⟩
    | smul r _ _ hv =>
      obtain ⟨A,hA⟩ := hv
      exact ⟨(r:ℂ) • A,fun x hx => by
        rw [LinearMap.smul_apply,inner_smul_left,hA x hx,real_inner_smul_left,Complex.ofReal_mul]
        simp⟩
  choose M hM using hr
  have hadd (u v : E) : M (u+v) = M u + M v := by
    apply equal_by_scores
    intro x hx
    rw [LinearMap.add_apply,inner_add_left,hM _ x hx,hM _ x hx,hM _ x hx,
      inner_add_left,Complex.ofReal_add]
  have hmul (r : ℝ) (u : E) : M (r • u) = r • M u := by
    apply equal_by_scores
    intro x hx
    rw [LinearMap.smul_apply,← Complex.coe_smul,inner_smul_left,hM _ x hx,hM _ x hx,
      real_inner_smul_left,Complex.ofReal_mul]
    simp
  refine ⟨⟨⟨M,hadd⟩,hmul⟩,?_⟩
  intro x hx
  change M (p x) = Q x
  apply equal_by_scores
  intro z hz
  rw [hM _ z hz,h.gram _ hx _ hz,(Q_props h.dim hx).2.2 z hz]

omit [FiniteDimensional ℝ E] in
private theorem complete_pair (h : ProjectorModel p) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫_ℂ = 0) :
    ∃ z : V, ‖z‖ = 1 ∧ ⟪x,z⟫_ℂ = 0 ∧ p x + p y + p z = 0 := by
  let s : Set (Fin 3) := {0,1}
  let f : Fin 3 → V := fun i => if i = 0 then x else y
  have hf : Orthonormal ℂ (s.domRestrict f) := by
    constructor
    · rintro ⟨i,hi⟩
      simp [Set.domRestrict,f,apply_ite norm,hx,hy]
    · rintro ⟨i,hi⟩ ⟨j,hj⟩ hij
      have hn : i ≠ j := fun e => hij (Subtype.ext e)
      simp only [s,Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
        simp_all [Set.domRestrict,f,inner_eq_zero_symm.mp hxy]
  obtain ⟨b,hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq (by rw [Fintype.card_fin,h.dim])
  have h0 : b 0 = x := by rw [hb 0 (by simp [s])]; simp [f]
  have h1 : b 1 = y := by rw [hb 1 (by simp [s])]; simp [f]
  refine ⟨b 2,b.orthonormal.1 _,?_,?_⟩
  · rw [← h0]
    exact b.orthonormal.inner_eq_zero (by decide)
  · simpa only [Fin.sum_univ_three,h0,h1] using h.sum_zero b

private theorem zero_projection (h : ProjectorModel p)
    (hb : ∀ u ∈ W, BalancedScore (p '' sphere (0 : V) 1) u)
    {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫_ℂ = 0)
    (hm : p x-p y ∈ W) : W.starProjection (p x+p y) = 0 := by
  have hd : ‖p x-p y‖^2 = 2 := by
    rw [← dist_eq_norm,h.dist_sq hx hy,hxy,norm_zero]
    norm_num
  have hr (z : V) (hz : ‖z‖ = 1) : ‖W.starProjection (p z)‖^2 ≤ 1/2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (balanced_radius h.compact hb
      (show p z ∈ p '' sphere (0 : V) 1 from ⟨z,by simpa using hz,rfl⟩)) 2
    rw [div_pow,h.diam_sq] at hh
    exact hh.trans (by norm_num)
  have h2 : ‖W.starProjection (p x)-W.starProjection (p y)‖^2 = 2 := by
    rw [← map_sub,Submodule.starProjection_eq_self_iff.mpr hm,hd]
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [map_add,norm_add_sq_real]
  rw [norm_sub_sq_real] at h2
  linarith [hr x hx,hr y hy]

private theorem intermediate_line (h : ProjectorModel p)
    (hb : ∀ u ∈ W, BalancedScore (p '' sphere (0 : V) 1) u)
    (hw : 2 ≤ Module.finrank ℝ W) :
    ∃ x, ‖x‖ = 1 ∧ W.starProjection (p x) ≠ 0 ∧ ‖W.starProjection (p x)‖^2 < 1/2 := by
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb',rfl⟩,hd,hm⟩ := h.diameter_in_subspace W hw
  have han : ‖a‖ = 1 := by simpa using ha
  have hbn : ‖b‖ = 1 := by simpa using hb'
  have hdist := h.dist_sq han hbn
  rw [hd,h.diam_sq] at hdist
  have hab : ⟪a,b⟫_ℂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  obtain ⟨c,hc,hac,hsum⟩ := h.complete_pair han hbn hab
  have h0 : W.starProjection (p c) = 0 := by
    rw [eq_neg_of_add_eq_zero_right hsum,map_neg,h.zero_projection hb han hbn hab hm,neg_zero]
  have h1 : W.starProjection (p a) ≠ 0 := by
    have he := h.zero_projection hb han hbn hab hm
    rw [map_add] at he
    intro hn
    rw [hn,zero_add] at he
    have hh := Submodule.starProjection_eq_self_iff.mpr hm
    rw [map_sub,hn,he,sub_zero] at hh
    have hh' := sub_eq_zero.mp hh.symm
    rw [hh',dist_self] at hd
    have hh'' := h.diam_sq
    rw [← hd] at hh''
    norm_num at hh''
  have hr : 1 < Module.rank ℝ V := by rw [← Module.finrank_eq_rank,finrank_real_of_complex,h.dim]; norm_num
  have hs := isConnected_sphere hr (0 : V) (show (0:ℝ) ≤ 1 by norm_num)
  have hp : ContinuousOn p (sphere (0 : V) 1) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε/2,by positivity,?_⟩
    intro y hy hyx
    have hnx : ‖x‖ = 1 := by simpa using hx
    have hny : ‖y‖ = 1 := by simpa using hy
    have hle : dist (p y) (p x)^2 ≤ 2 * dist y x ^ 2 := by
      rw [h.dist_sq hny hnx,dist_eq_norm,norm_sub_sq (𝕜 := ℂ),hnx,hny]
      change _ ≤ 2 * ((1:ℝ)^2 - 2 * (⟪y,x⟫_ℂ).re + 1^2)
      nlinarith [sq_nonneg (1 - ‖⟪y,x⟫_ℂ‖),Complex.re_le_norm ⟪y,x⟫_ℂ]
    nlinarith [sq_nonneg (dist y x),dist_nonneg (x := y) (y := x)]
  let f (x : V) := ‖W.starProjection (p x)‖^2
  have hf : ContinuousOn f (sphere (0 : V) 1) :=
    (W.starProjection.continuous.comp_continuousOn hp).norm.pow 2
  have hf0 : f c = 0 := by simp [f,h0]
  have hf1 : 0 < f a := pow_pos (norm_pos_iff.mpr h1) _
  let t := min (f a) (1/4)
  have ht : 0 < t := lt_min hf1 (by norm_num)
  obtain ⟨x,hx,he⟩ := hs.isPreconnected.intermediate_value₂
    (show c ∈ sphere (0 : V) 1 by simpa using hc) ha hf continuousOn_const
    (hf0.trans_le ht.le) (min_le_left (f a) (1/4))
  change f x = t at he
  exact ⟨x,by simpa using hx,fun hn => ht.ne (by simp [← he,f,hn]),
    he.trans_lt ((min_le_right _ _).trans_lt (by norm_num))⟩

private theorem no_eigenvalue (h : ProjectorModel p)
    (hb : ∀ u ∈ W, BalancedScore (p '' sphere (0 : V) 1) u)
    {x y z : V} (hx : ‖x‖ = 1)
    (h0 : W.starProjection (p x) ≠ 0) (hr : ‖W.starProjection (p x)‖^2 < 1/2)
    (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hyz : ⟪y,z⟫_ℂ = 0)
    (hm : p y - p z ∈ W) {c : ℂ} (he : c • x = (Q y - Q z) x) : False := by
  have hzero := h.zero_projection hb hy hz hyz hm
  have hd : ‖p y-p z‖^2 = 2 := by
    rw [← dist_eq_norm,h.dist_sq hy hz,hyz,norm_zero]
    norm_num
  have hlt : ‖⟪p y-p z,p x⟫_ℝ‖ < 1 := by
    have ho := W.starProjection_inner_eq_zero (p x) _ hm
    rw [inner_sub_left,sub_eq_zero] at ho
    rw [real_inner_comm (p x) (p y-p z),ho]
    apply (norm_inner_le_norm _ _).trans_lt
    apply (sq_lt_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow,hd]
    linarith
  have hc : ‖c‖ < 1 := by
    have hh := congrArg (fun v => ⟪v,x⟫_ℂ) he
    change ⟪c • x,x⟫_ℂ = ⟪(Q y - Q z) x,x⟫_ℂ at hh
    rw [inner_smul_left,inner_self_eq_one_of_norm_eq_one hx,mul_one,LinearMap.sub_apply,
      inner_sub_left,(Q_props h.dim hy).2.2 x hx,(Q_props h.dim hz).2.2 x hx,
      ← Complex.ofReal_sub] at hh
    rw [inner_sub_left,h.gram _ hy _ hx,h.gram _ hz _ hx] at hlt
    have hhn := congrArg norm hh
    rw [Complex.norm_conj,Complex.norm_real] at hhn
    exact hhn.trans_lt hlt
  rw [LinearMap.sub_apply,Q_apply,Q_apply,sub_sub_sub_cancel_right] at he
  have hyx : ⟪y,x⟫_ℂ = 0 := by
    have hh := congrArg (fun v => ⟪y,v⟫_ℂ) he
    simp only [inner_smul_right,inner_sub_right,inner_self_eq_one_of_norm_eq_one hy,
      hyz,mul_zero,sub_zero,mul_one] at hh
    by_contra hn
    have hc1 := mul_right_cancel₀ hn (hh.trans (one_mul _).symm)
    simp [hc1] at hc
  have hzx : ⟪z,x⟫_ℂ = 0 := by
    have hh := congrArg (fun v => ⟪z,v⟫_ℂ) he
    simp only [inner_smul_right,inner_sub_right,inner_self_eq_one_of_norm_eq_one hz,
      inner_eq_zero_symm.mp hyz,mul_zero,zero_sub,mul_one] at hh
    by_contra hn
    have hc1 := mul_right_cancel₀ hn (hh.trans (neg_one_mul _).symm)
    simp [hc1] at hc
  have hs : p y + p z + p x = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,h.norm_sq hy,h.norm_sq hz,h.norm_sq hx,
      h.gram _ hy _ hz,h.gram _ hy _ hx,h.gram _ hz _ hx,hyz,hyx,hzx]
    norm_num
  exact h0 (by rw [eq_neg_of_add_eq_zero_right hs,map_neg,hzero,neg_zero])

/-- Every balanced subspace of the centered complex projective plane
has real dimension at most four. -/
theorem balanced_rank_four (h : ProjectorModel p)
    (hb : ∀ u ∈ W, BalancedScore (p '' sphere (0 : V) 1) u) :
    Module.finrank ℝ W ≤ 4 := by
  by_cases hw : 2 ≤ Module.finrank ℝ W
  · obtain ⟨x,hx,h0,hr⟩ := h.intermediate_line hb hw
    obtain ⟨M,hM⟩ := h.operator_map
    let U := (ℂ ∙ x)ᗮ
    let : Fact (Module.finrank ℂ V = 2 + 1) := ⟨h.dim⟩
    have hU : Module.finrank ℂ U = 2 := Submodule.finrank_orthogonal_span_singleton
      (n := 2) (by intro he; simp [he] at hx)
    have hdim : Module.finrank ℝ U = 4 := by rw [finrank_real_of_complex,hU]
    let N : E →ₗ[ℝ] U :=
      { toFun := fun w => U.orthogonalProjectionOnto (M w x)
        map_add' := by intro a b; rw [map_add,LinearMap.add_apply,map_add]
        map_smul' := by
          intro r a
          rw [map_smul,LinearMap.smul_apply,← Complex.coe_smul,map_smul,Complex.coe_smul]
          rfl }
    suffices hi : Function.Injective (N.comp W.subtype) by
      exact (LinearMap.finrank_le_finrank_of_injective hi).trans_eq hdim
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro w hw
    change N (w : E) = 0 at hw
    change w = 0
    apply Subtype.ext
    change (w:E) = 0
    by_contra hn
    obtain ⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,hd,a,ha⟩ := h.balanced_chord hn (hb _ w.property)
    have hna : a ≠ 0 := fun h' => hn (by rw [ha,h',zero_smul])
    have hm := (W.smul_mem_iff hna).mp (show a • (p y-p z) ∈ W by rw [← ha]; exact w.property)
    have hyn : ‖y‖ = 1 := by simpa using hy
    have hzn : ‖z‖ = 1 := by simpa using hz
    have hh := h.dist_sq hyn hzn
    rw [hd,h.diam_sq] at hh
    have hyz : ⟪y,z⟫_ℂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    rw [ha,map_smul] at hw
    have he : U.orthogonalProjectionOnto (M (p y-p z) x) = 0 :=
      (smul_eq_zero.mp hw).resolve_left hna
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff,map_sub,hM y hyn,hM z hzn] at he
    unfold U at he
    rw [Submodule.orthogonal_orthogonal] at he
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
    exact h.no_eigenvalue hb hx h0 hr hyn hzn hyz hm hc
  · omega

omit [FiniteDimensional ℝ G] in
/-- The dimension of the strict-loss kernel is bounded both by four
and by one less than the rank of the affine map. -/
theorem affine_loss_kernel_rank (h : ProjectorModel p) (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (hloss : D < Real.sqrt 2 * ‖T.toContinuousLinearMap‖) :
    Module.finrank ℝ (LinearMap.ker (projectorDefect T.rangeRestrict (D^2/2))) ≤
      min 4 (Module.finrank ℝ (LinearMap.range T) - 1) := by
  let C := p '' sphere (0 : V) 1
  let R := T.rangeRestrict
  have hR : diam (R '' C) = D := by
    have hi : Isometry (Subtype.val : LinearMap.range T → G) := isometry_subtype_coe
    rw [← hi.diam_image,Set.image_image]
    exact hd
  have hneg : ∃ v : E, (D^2/2) * ‖v‖^2 < ‖R v‖^2 := negative_defect hD hloss
  refine le_min (h.balanced_rank_four (h.balanced_kernel (h.projector_pairs hD hR) hneg)) ?_
  have := affine_loss_kernel_lt hD hloss
  omega

end BorsukParity.ProjectorModel
