module

public import BorsukParity.ProjectorGeometry

@[expose] public section

/-! The Bloch sphere in complex scalar coordinates. A point away from the
south pole admits a normalized lift with first coordinate real and positive.
The overlap formula is independent of this choice of phase. -/

open scoped InnerProductSpace ComplexConjugate

namespace BorsukParity.ProjectorModel

private theorem three_inner (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u,v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply]

theorem bloch_scalars (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
    ∃ a b : ℂ, ‖a‖^2 + ‖b‖^2 = 1 ∧ ‖a‖^2 - ‖b‖^2 = u 0 ∧
      2 * (conj a * b).re = u 1 ∧ 2 * (conj a * b).im = u 2 := by
  have hs : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    rw [sq, sq, sq, ← three_inner, real_inner_self_eq_norm_sq, hu, one_pow]
  have h : -1 ≤ u 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  rcases h.eq_or_lt with h₀ | h₀
  · have h₁ : u 1 = 0 := by nlinarith [sq_nonneg (u 2)]
    have h₂ : u 2 = 0 := by nlinarith
    exact ⟨0, 1, by simp [← h₀, h₁, h₂]⟩
  let a := Real.sqrt ((1+u 0)/2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha₂ : a^2 = (1+u 0)/2 := Real.sq_sqrt (by linarith)
  let b : ℂ := ⟨u 1 / (2*a), u 2 / (2*a)⟩
  have ha' : ‖(a:ℂ)‖^2 = (1+u 0)/2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ha₂]
  have hb : ‖b‖^2 = (1-u 0)/2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    change (u 1 / (2*a))^2 + (u 2 / (2*a))^2 = _
    rw [div_pow, div_pow, ← add_div, div_eq_iff (by positivity), mul_pow, ha₂]
    linarith only [hs]
  refine ⟨a, b, by linarith [ha',hb], by linarith [ha',hb], ?_, ?_⟩
  · simp only [b, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    field_simp
  · simp only [b, Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    field_simp

theorem bloch_inner {u v : EuclideanSpace ℝ (Fin 3)} {a b c d : ℂ}
    (ha : ‖a‖^2 + ‖b‖^2 = 1 ∧ ‖a‖^2 - ‖b‖^2 = u 0 ∧
      2 * (conj a * b).re = u 1 ∧ 2 * (conj a * b).im = u 2)
    (hc : ‖c‖^2 + ‖d‖^2 = 1 ∧ ‖c‖^2 - ‖d‖^2 = v 0 ∧
      2 * (conj c * d).re = v 1 ∧ 2 * (conj c * d).im = v 2) :
    2 * ‖conj a * c + conj b * d‖^2 = 1 + ⟪u,v⟫_ℝ := by
  obtain ⟨ha₀,ha₁,ha₂,ha₃⟩ := ha
  obtain ⟨hc₀,hc₁,hc₂,hc₃⟩ := hc
  calc
    _ = (‖a‖^2 + ‖b‖^2)*(‖c‖^2 + ‖d‖^2) + ⟪u,v⟫_ℝ := by
      rw [three_inner, ← ha₁, ← ha₂, ← ha₃, ← hc₁, ← hc₂, ← hc₃]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    _ = _ := by rw [ha₀, hc₀, one_mul]

end BorsukParity.ProjectorModel
