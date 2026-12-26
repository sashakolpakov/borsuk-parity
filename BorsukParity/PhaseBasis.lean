module

public import BorsukParity.ProjectionDiameter

@[expose] public section

/-! The seven phase labels for a hyperplane projection only use rays
whose middle coordinate has squared modulus at most 3/5. For those rays
the missing Hermitian form distinguishes disjoint coordinate supports,
including the case of a repeated eigenvalue. -/

open scoped InnerProductSpace

namespace BorsukParity.ProjectorModel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : V → E}

private theorem ordered_basis (h : ProjectorModel p) {u : E} (hu : u ≠ 0) :
    ∃ (b : OrthonormalBasis (Fin 3) ℂ V) (r a : ℝ), 0 ≤ a ∧ a ≤ 1/2 ∧
      r • u = p (b 0) - (a • p (b 1) + (1-a) • p (b 2)) := by
  obtain ⟨z,x,y,hz,hx,hy,hzx,hzy,hxy,r,a,_,ha,he⟩ := h.spectral_triple hu
  have mk (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
      (hzv : ⟪z,v⟫_ℂ = 0) (hzw : ⟪z,w⟫_ℂ = 0) (hvw : ⟪v,w⟫_ℂ = 0) :
      ∃ b : OrthonormalBasis (Fin 3) ℂ V, b 0 = z ∧ b 1 = v ∧ b 2 = w := by
    let f : Fin 3 → V := ![z,v,w]
    have ho : Orthonormal ℂ f := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [f,hz,hv,hw,hzv,hzw,hvw,inner_eq_zero_symm.mp hzv,
          inner_eq_zero_symm.mp hzw,inner_eq_zero_symm.mp hvw]
    have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank' (by rw [h.dim,Fintype.card_fin])
    exact ⟨OrthonormalBasis.mk ho hs.ge,by simp [f],by simp [f],by simp [f]⟩
  rcases le_total a (1/2) with hle | hle
  · obtain ⟨b,h₀,h₁,h₂⟩ := mk x y hx hy hzx hzy hxy
    exact ⟨b,r,a,ha.1,hle,by rwa [h₀,h₁,h₂]⟩
  · obtain ⟨b,h₀,h₁,h₂⟩ := mk y x hy hx hzy hzx (inner_eq_zero_symm.mp hxy)
    refine ⟨b,r,1-a,sub_nonneg.mpr ha.2,by linarith,?_⟩
    rw [h₀,h₁,h₂,sub_sub_cancel,add_comm,he]

/-- With the eigenvalues scaled to 1, −a, −(1−a) and a ≤ 1/2, a ray
missing the last coordinate has strictly positive height under the
middle cutoff. A ray missing the first has nonpositive height. -/
private theorem phase_separation {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (x y : EuclideanSpace ℂ (Fin 3)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxm : ‖x 1‖^2 ≤ 3/5) (hym : ‖y 1‖^2 ≤ 3/5)
    (hmiss : ∀ i, x i = 0 ∨ y i = 0)
    (he : ‖x 0‖^2 - (a*‖x 1‖^2 + (1-a)*‖x 2‖^2) =
          ‖y 0‖^2 - (a*‖y 1‖^2 + (1-a)*‖y 2‖^2)) : False := by
  have sign (w : EuclideanSpace ℂ (Fin 3)) (hw : ‖w‖ = 1) (hm : ‖w 1‖^2 ≤ 3/5) :
      (w 0 = 0 → ‖w 0‖^2 - (a*‖w 1‖^2 + (1-a)*‖w 2‖^2) ≤ 0) ∧
      (w 2 = 0 → 0 < ‖w 0‖^2 - (a*‖w 1‖^2 + (1-a)*‖w 2‖^2)) := by
    constructor
    · intro h₀
      rw [h₀,norm_zero]
      linarith only [mul_nonneg ha (sq_nonneg ‖w 1‖),
        mul_nonneg (show 0 ≤ 1-a by linarith) (sq_nonneg ‖w 2‖)]
    · intro h₂
      have hh := EuclideanSpace.norm_sq_eq w
      rw [hw,Fin.sum_univ_three,h₂,norm_zero] at hh
      rw [h₂,norm_zero]
      linarith only [hh,hm,mul_le_mul_of_nonneg_right ha' (sq_nonneg ‖w 1‖)]
  obtain ⟨x₀,x₂⟩ := sign x hx hxm
  obtain ⟨y₀,y₂⟩ := sign y hy hym
  rcases hmiss 0 with hx₀|hy₀ <;> rcases hmiss 2 with hx₂|hy₂
  · exact (x₂ hx₂).not_ge (x₀ hx₀)
  · exact (y₂ hy₂).not_ge (he ▸ x₀ hx₀)
  · exact (x₂ hx₂).not_ge (he.symm ▸ y₀ hy₀)
  · exact (y₂ hy₂).not_ge (y₀ hy₀)

theorem phase_basis [FiniteDimensional ℝ E] (h : ProjectorModel p) {W : Submodule ℝ E}
    (hw : Module.finrank ℝ Wᗮ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℂ V,
      ∀ x : V, ‖x‖ = 1 → ∀ y : V, ‖y‖ = 1 →
        dist (W.starProjection (p x)) (W.starProjection (p y)) ^ 2 = 2 →
        ‖b.repr x 1‖^2 ≤ 3/5 → ‖b.repr y 1‖^2 ≤ 3/5 →
        (∀ i, b.repr x i = 0 ∨ b.repr y i = 0) → False := by
  have : Nontrivial Wᗮ := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  obtain ⟨u,hu⟩ := exists_ne (0 : Wᗮ)
  obtain ⟨b,r,a,ha,ha',he⟩ := h.ordered_basis (show (u:E) ≠ 0 from fun e => hu (Subtype.ext e))
  refine ⟨b,?_⟩
  intro x hx y hy hd hxm hym hmiss
  have hW : p x - p y ∈ W := by
    rw [W.mem_iff_norm_starProjection]
    refine le_antisymm (W.norm_starProjection_apply_le _) ?_
    rw [map_sub,← dist_eq_norm,← dist_eq_norm,← sq_le_sq₀ dist_nonneg dist_nonneg,
      hd,h.dist_sq hx hy]
    linarith [sq_nonneg ‖⟪x,y⟫_ℂ‖]
  have score (w : V) (hw : ‖w‖ = 1) :
      ⟪r • (u:E),p w⟫_ℝ = ‖b.repr w 0‖^2 - (a*‖b.repr w 1‖^2 + (1-a)*‖b.repr w 2‖^2) := by
    rw [he,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      h.gram _ (b.orthonormal.1 _) _ hw,h.gram _ (b.orthonormal.1 _) _ hw,
      h.gram _ (b.orthonormal.1 _) _ hw]
    simp only [OrthonormalBasis.repr_apply_apply]
    ring
  have hs := Submodule.inner_left_of_mem_orthogonal hW (Wᗮ.smul_mem r u.property)
  rw [inner_sub_right,score x hx,score y hy] at hs
  exact phase_separation ha ha' (b.repr x) (b.repr y) (by simpa) (by simpa)
    hxm hym hmiss (sub_eq_zero.mp hs)

end BorsukParity.ProjectorModel
