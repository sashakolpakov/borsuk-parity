module

public import BorsukParity.ProjectorGeometry

@[expose] public section

/-! The second omitted score on the plane of the two extreme axes.
Its diagonal entries agree, so only the relative phase remains in
the off-diagonal contribution. -/

open scoped InnerProductSpace ComplexConjugate

namespace BorsukParity.ProjectorModel

private theorem block_scalar (a b L : ℂ) (d : ℝ) (hn : ‖a‖^2 + ‖b‖^2 = 1) :
    a * (conj a * d + conj b * L) + b * (conj a * conj L + conj b * d) =
      ((d + 2 * (a * conj b * L).re : ℝ) : ℂ) := by
  calc
    _ = (a * conj a + b * conj b) * d +
        (a * conj b * L + conj (a * conj b * L)) := by
      simp only [map_mul,starRingEnd_self_apply]
      ring
    _ = _ := by
      rw [Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq,← Complex.ofReal_add,hn,Complex.ofReal_one,
        one_mul,Complex.add_conj]
      push_cast
      ring

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : V → E} {B : E} {T : V →ₗ[ℂ] V}

theorem block_score (b : OrthonormalBasis (Fin 3) ℂ V)
    (hs : T.IsSymmetric)
    (he : ∀ x, ‖x‖ = 1 → ⟪T x,x⟫_ℂ = (⟪B,p x⟫_ℝ:ℂ))
    (hd : ⟪B,p (b 0)⟫_ℝ = ⟪B,p (b 2)⟫_ℝ)
    {x : V} (hx : ‖x‖ = 1) (hm : b.repr x 1 = 0) :
    ⟪B,p x⟫_ℝ = ⟪B,p (b 0)⟫_ℝ +
      2*(b.repr x 0 * conj (b.repr x 2) * ⟪T (b 2),b 0⟫_ℂ).re := by
  have hn := EuclideanSpace.norm_sq_eq (b.repr x)
  rw [b.repr.norm_map,hx,one_pow,Fin.sum_univ_three,hm,norm_zero,zero_pow (by decide : 2 ≠ 0),
    add_zero] at hn
  have hx' : x = b.repr x 0 • b 0 + b.repr x 2 • b 2 := by
    have hr := b.sum_repr x
    rw [Fin.sum_univ_three,hm,zero_smul,add_zero] at hr
    exact hr.symm
  have hconj : ⟪T (b 0),b 2⟫_ℂ = conj ⟪T (b 2),b 0⟫_ℂ := by
    rw [hs,inner_conj_symm]
  apply Complex.ofReal_injective
  rw [← he _ hx]
  conv_lhs => rw [hx']
  simp only [map_add,map_smul,inner_add_left,inner_smul_left,inner_add_right,
    inner_smul_right,he _ (b.orthonormal.1 _),← hd,hconj]
  exact block_scalar _ _ _ _ hn.symm

end BorsukParity.ProjectorModel
