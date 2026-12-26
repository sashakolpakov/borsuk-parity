module

public import BorsukParity.SupportHigh

@[expose] public section

/-! The first six support coefficients. Degree three is the only case
that uses the quartic constraint. We retain the factors m−1 and m+1 in
the first eigenvalues to make the cancellations explicit. -/

namespace BorsukParity.Support

variable {m t : ℝ} {η : ℕ → ℝ}

private theorem low_values (hm : 13 ≤ m) (h₀ : η 0 = 1) (h₁ : η 1 = -t)
    (hr : ∀ j : ℕ, ((j:ℝ)+m-1)*η (j+2) =
      (2*(j:ℝ)+m)*(-t)*η (j+1)-((j:ℝ)+1)*η j) :
    (m-1)*η 2 = m*t^2-1 ∧
    (m-1)*η 3 = t*(3-(m+2)*t^2) ∧
    (m-1)*(m+1)*η 4 = (m-1)*(m+1)*t^4 - 6*t^2*(1-t^2)*(m+1) + 3*(1-t^2)^2 ∧
    (m-1)*(m+1)*η 5 = t*(-(m-1)*(m+1)*t^4 + 10*t^2*(1-t^2)*(m+1) - 15*(1-t^2)^2) := by
  have r₀ := hr 0
  have r₁ := hr 1
  have r₂ := hr 2
  have r₃ := hr 3
  norm_num [h₀,h₁] at r₀ r₁ r₂ r₃
  have h₂ : (m-1)*η 2 = m*t^2-1 := by linarith only [r₀]
  have h₃ : (m-1)*η 3 = t*(3-(m+2)*t^2) := by
    apply mul_left_cancel₀ (show m ≠ 0 by linarith)
    linear_combination (m-1)*r₁ - (m+2)*t*h₂
  have h₄ : (m-1)*(m+1)*η 4 =
      (m-1)*(m+1)*t^4 - 6*t^2*(1-t^2)*(m+1) + 3*(1-t^2)^2 := by
    linear_combination (m-1)*r₂ - (m+4)*t*h₃ - 3*h₂
  refine ⟨h₂,h₃,h₄,?_⟩
  apply mul_left_cancel₀ (show m+2 ≠ 0 by linarith)
  linear_combination (m-1)*(m+1)*r₃ - (m+6)*t*h₄ - 4*(m+1)*h₃

private theorem bound_four (hm : 13 ≤ m) (hl : 1/3 ≤ t^2) (hu : t^2 ≤ 2/5) {x : ℝ}
    (h₄ : (m-1)*(m+1)*x = (m-1)*(m+1)*t^4 - 6*t^2*(1-t^2)*(m+1) + 3*(1-t^2)^2) :
    x ≤ 4/25 := by
  have hp := mul_pos (show 0 < m-1 by linarith) (show 0 < m+1 by linarith)
  have h : 0 ≤ 2*t^2*(m+1)-(1-t^2) := by
    linarith only [hl, mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hm)]
  have hh : t^4 ≤ 4/25 := by nlinarith [sq_nonneg t]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₄, mul_nonneg h (show 0 ≤ 1-t^2 by linarith),
    mul_le_mul_of_nonneg_left hh hp.le]

private theorem bound_five (hm : 13 ≤ m) (ht : 0 < t) (hl : 1/3 ≤ t^2) (hu : t^2 ≤ 2/5)
    {x : ℝ} (h₅ : (m-1)*(m+1)*x =
      t*(-(m-1)*(m+1)*t^4 + 10*t^2*(1-t^2)*(m+1) - 15*(1-t^2)^2)) :
    x ≤ 1/10 := by
  have hp' : 0 < m+1 := by linarith
  have hp := mul_pos (show 0 < m-1 by linarith) hp'
  have h₁ : 1/9 ≤ t^4 := by nlinarith [sq_nonneg (t^2-1/3)]
  have h₂ : 10*t^2*(1-t^2) ≤ 5/2 := by nlinarith [sq_nonneg (t^2-1/2)]
  have h : -(m-1)*(m+1)*t^4 + 10*t^2*(1-t^2)*(m+1) - 15*(1-t^2)^2 ≤
      (m-1)*(m+1)*(1/10) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hp.le, mul_le_mul_of_nonneg_right h₂ hp'.le,
      sq_nonneg (1-t^2), mul_nonneg (sub_nonneg.mpr hm) hp'.le,hp']
  apply le_of_mul_le_mul_left _ hp
  rw [h₅]
  exact (mul_le_mul_of_nonneg_left h ht.le).trans
    (mul_le_of_le_one_left (by positivity) (by nlinarith))

private theorem bound_three (hm : 13 ≤ m) (hc : 4*t^4+(3*m-6)*t^2 ≤ m) {x y : ℝ}
    (h₂ : (m-1)*x = m*t^2-1)
    (h₄ : (m-1)*(m+1)*y = (m-1)*(m+1)*t^4 - 6*t^2*(1-t^2)*(m+1) + 3*(1-t^2)^2) :
    3*(3+m-1)^2*x + (3-1)^2*(3+m-2)*y ≤ m*(2*3+m-2) := by
  have hm₀ : 0 < m := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < m-1 by linarith)
  linear_combination 3*(m+2)^2*h₂ + 4*h₄ + (m+2)*(m+4)*hc

theorem coeff_low (hm : 13 ≤ m) (ht : 0 < t) (hl : 1/3 ≤ t^2) (hu : t^2 ≤ 2/5)
    (hc : 4*t^4+(3*m-6)*t^2 ≤ m)
    (hr : ∀ j : ℕ, ((j:ℝ)+m-1)*latitudeEigen m t (j+2) =
      (2*(j:ℝ)+m)*(-t)*latitudeEigen m t (j+1) - ((j:ℝ)+1)*latitudeEigen m t j)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k < 7) :
    (k:ℝ)*(k+m-1:ℝ)^2*latitudeEigen m t (k-1) +
      ((k:ℝ)-1)^2*(k+m-2:ℝ)*latitudeEigen m t (k+1) ≤ m*(2*k+m-2:ℝ) := by
  have := SphereLaw.coord_probability (show 2 ≤ m-1 by linarith)
  have h₀ : latitudeEigen m t 0 = 1 := by simp [latitudeEigen]
  have h₁ : latitudeEigen m t 1 = -t := by simp [latitudeEigen,balancedEigenBase]
  obtain ⟨h₂,h₃,h₄,h₅⟩ := low_values hm h₀ h₁ hr
  have h₃' : latitudeEigen m t 3 ≤ 0 := by
    have h : 3-(m+2)*t^2 ≤ 0 := by
      linarith only [hl,mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg t)]
    apply le_of_mul_le_mul_left _ (show 0 < m-1 by linarith)
    rw [h₃,mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le h
  have h₅' := bound_five hm ht hl hu h₅
  have he (j : ℕ) (hj : 6 ≤ j) : latitudeEigen m t j ≤ 1/10 :=
    (eigen_even_bound hm hu (show 2*3 ≤ j by omega)).trans (moment_three (by linarith))
  interval_cases k <;> push_cast
  · norm_num [h₀]
    exact le_of_eq (by ring)
  · apply weighted_bound hm (by norm_num) (show latitudeEigen m t 1 ≤ 0 by linarith) h₃'
    unfold weight
    linarith only [hm]
  · exact bound_three hm hc h₂ h₄
  · apply weighted_bound hm (by norm_num) (show latitudeEigen m t 3 ≤ 1/10 by linarith) h₅'
    unfold weight
    linarith only [hm]
  · apply weighted_bound hm (by norm_num) (bound_four hm hl hu h₄)
      (show latitudeEigen m t 6 ≤ 4/25 by linarith [he 6 (by decide)])
    unfold weight
    linarith only [hm]
  · apply weighted_bound hm (by norm_num) h₅' (he 7 (by decide))
    unfold weight
    linarith only [hm]

end BorsukParity.Support
