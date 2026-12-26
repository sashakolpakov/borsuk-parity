module

public import BorsukParity.LatitudeSpectrum

@[expose] public section

/-! Integer moments controlling the higher support coefficients of §10.
Put V = 1−Y² and Z = 1−3V/5. The latter dominates the squared modulus
in the eigenvalue formula throughout the required range of t.
The mixed moments of V and Z can be computed from the normalization
integral, so only integer powers are needed. -/

open MeasureTheory Filter
open scoped InnerProductSpace

namespace BorsukParity.Support
open SphereLaw

noncomputable section

variable {d : ℝ}

def mixed (d : ℝ) (s n : ℕ) : ℝ :=
  ∫ y, (1-y^2)^s * (1-3/5*(1-y^2))^n ∂coordLaw d

private theorem mixed_integrable (hd : 2 ≤ d) (s n : ℕ) :
    Integrable (fun y => (1-y^2)^s * (1-3/5*(1-y^2))^n) (coordLaw d) := by
  have := coord_probability hd
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [coord_ae d] with y hy
  have h : 0 ≤ 1-y^2 := sub_nonneg.mpr hy
  have h' : 0 ≤ 1-3/5*(1-y^2) := by linarith [sq_nonneg y]
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_mul (pow_le_one₀ h (by linarith [sq_nonneg y]))
    (pow_le_one₀ h' (by linarith)) (by positivity) zero_le_one).trans_eq (by ring)

private theorem mixed_nonneg (d : ℝ) (s n : ℕ) : 0 ≤ mixed d s n := by
  apply integral_nonneg_of_ae
  filter_upwards [coord_ae d] with y hy
  have h : 0 ≤ 1-y^2 := sub_nonneg.mpr hy
  have h' : 0 ≤ 1-3/5*(1-y^2) := by linarith [sq_nonneg y]
  positivity

private theorem mixed_succ (hd : 2 ≤ d) (s n : ℕ) :
    mixed d s (n+1) = mixed d s n - 3/5 * mixed d (s+1) n := by
  unfold mixed
  rw [← integral_const_mul,← integral_sub (mixed_integrable hd s n)
    ((mixed_integrable hd (s+1) n).const_mul _)]
  apply integral_congr_ae
  filter_upwards with y
  rw [pow_succ _ n, pow_succ _ s]
  ring

private theorem mixed_zero (hd : 2 ≤ d) (s : ℕ) :
    mixed d s 0 = (1 / mass d) * mass (d+2*s) := by
  have := (mass_bounds hd).1
  simp only [mixed, pow_zero, mul_one]
  rw [coordLaw, integral_map measurable_cosine.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun t : ℝ => (1-t^2)^s) _),
    cotangentLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    show mass (d+2*s) = ∫ t : ℝ, (1+t^2)^(-(d+2*s)/2) from rfl, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have h : 1 - cosine t ^ 2 = (1+t^2)⁻¹ := by
    rw [cosine,div_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity), h, inv_pow,
    show -(d+2*s)/2 = -d/2 + -(s:ℝ) by ring,
    Real.rpow_add (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast]
  ring

private theorem mixed_initial (hd : 2 ≤ d) (s : ℕ) :
    (d+2*s)*mixed d (s+1) 0 = (d-1+2*s)*mixed d s 0 := by
  have h := mass_step (show 2 ≤ d+2*s by linarith [(Nat.cast_nonneg (α := ℝ) s)])
  rw [mixed_zero hd,mixed_zero hd,Nat.cast_add,Nat.cast_one,
    show d+2*((s:ℝ)+1) = d+2*s+2 by ring]
  linear_combination (1/mass d) * h

/-- Increment the power of V. Multiplying an identity by Z amounts to
subtracting three fifths of the identity at the next power of V. -/
private theorem mixed_step (hd : 2 ≤ d) (s n : ℕ) :
    5*(d+2*s+2*((n:ℝ)+1))*mixed d (s+1) (n+1) =
      5*(d-1+2*s)*mixed d s (n+1) + 4*((n:ℝ)+1)*mixed d (s+1) n := by
  induction n generalizing s with
  | zero =>
    have h₁ := mixed_initial hd s
    have h₂ := mixed_initial hd (s+1)
    rw [mixed_succ hd (s+1) 0,mixed_succ hd s 0]
    push_cast at h₂ ⊢
    linarith only [h₁,h₂]
  | succ n ih =>
    have h₁ := ih s
    have h₂ := ih (s+1)
    rw [mixed_succ hd (s+1) (n+1),mixed_succ hd s (n+1)]
    rw [mixed_succ hd (s+1) n] at h₁ h₂ ⊢
    push_cast at h₂ ⊢
    linarith only [h₁,h₂]

/-- The majorant for the eigenvalues of degrees 2n and higher. -/
def moment (d : ℝ) (n : ℕ) : ℝ := mixed d 0 n

theorem moment_nonneg (d : ℝ) (n : ℕ) : 0 ≤ moment d n := mixed_nonneg d 0 n

private theorem moment_recurrence (hd : 2 ≤ d) (n : ℕ) :
    5*(d+2*((n:ℝ)+1))*moment d (n+2) =
      (2*d+14*((n:ℝ)+1)+3)*moment d (n+1) - 4*((n:ℝ)+1)*moment d n := by
  have h := mixed_step hd 0 n
  simp only [Nat.cast_zero,mul_zero,add_zero,zero_add] at h
  unfold moment
  rw [mixed_succ hd 0 (n+1)]
  rw [mixed_succ hd 0 n] at h ⊢
  linarith only [h]

theorem moment_step (hd : 2 ≤ d) (n : ℕ) :
    5*(d+2*n)*moment d (n+1) ≤ (5*(d+2*n)-3*(d-1))*moment d n := by
  have h : (d-1)*mixed d 0 n ≤ (d+2*n)*mixed d 1 n := by
    cases n with
    | zero => simpa using (mixed_initial hd 0).ge
    | succ n =>
      have h := mixed_step hd 0 n
      push_cast at h ⊢
      linarith only [h, show 0 ≤ 4*((n:ℝ)+1)*mixed d 1 n by
        have := mixed_nonneg d 1 n
        positivity]
  unfold moment
  rw [mixed_succ hd]
  linarith only [h]

theorem moment_mono (hd : 2 ≤ d) : Antitone (moment d) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold moment
  rw [mixed_succ hd]
  exact sub_le_self _ (mul_nonneg (by norm_num) (mixed_nonneg _ _ _))

theorem moment_three (hd : 12 ≤ d) : moment d 3 ≤ 1/10 := by
  have hd' : 2 ≤ d := by linarith
  have := coord_probability hd'
  have h₀ : moment d 0 = 1 := by simp [moment,mixed]
  have h₁ : 5*d*moment d 1 = 2*d+3 := by
    have h := mixed_initial hd' 0
    simp only [Nat.cast_zero,mul_zero,add_zero] at h
    unfold moment at h₀ ⊢
    rw [mixed_succ hd' 0 0]
    rw [h₀] at h ⊢
    linarith only [h]
  have h₂ := moment_recurrence hd' 0
  have h₃ := moment_recurrence hd' 1
  rw [h₀] at h₂
  push_cast at h₂ h₃
  have h : 125*d*(d+2)*(d+4)*moment d 3 =
      (2*d+31)*((2*d+17)*(2*d+3)-20*d)-40*(d+2)*(2*d+3) := by
    linear_combination 25*d*(d+2)*h₃ + 5*d*(2*d+31)*h₂ +
      ((2*d+31)*(2*d+17)-40*(d+2))*h₁
  have hd₀ : 0 < d := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 125*d*(d+2)*(d+4) by positivity)
  have hy : 0 ≤ d-12 := sub_nonneg.mpr hd
  linarith only [h,show 0 ≤ 45*(d-12)^3+1530*(d-12)^2+13860*(d-12)+10350 by positivity]

variable {m t : ℝ}

private theorem base_bounds (hu : t^2 ≤ 2/5) {y : ℝ} (hy : y^2 ≤ 1) :
    ‖balancedEigenBase t y‖^2 ≤ 1-3/5*(1-y^2) ∧ ‖balancedEigenBase t y‖ ≤ 1 := by
  have he : ‖balancedEigenBase t y‖^2 = t^2 + (1-t^2)*y^2 := by
    rw [balancedEigenBase,Complex.norm_add_mul_I,Real.sq_sqrt (by positivity),
      neg_sq,mul_pow,Real.sq_sqrt (by linarith)]
  have h : ‖balancedEigenBase t y‖^2 ≤ 1-3/5*(1-y^2) := by
    linarith only [he,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hy)]
  refine ⟨h,(sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_⟩
  linarith only [h,hy]

private theorem moment_integrable (hd : 2 ≤ d) (n : ℕ) :
    Integrable (fun y => (1-3/5*(1-y^2))^n) (coordLaw d) := by
  simpa only [pow_zero,one_mul] using mixed_integrable hd 0 n

theorem eigen_even_bound (hm : 13 ≤ m) (hu : t^2 ≤ 2/5)
    {n j : ℕ} (hj : 2*n ≤ j) : latitudeEigen m t j ≤ moment (m-1) n := by
  have hd : 2 ≤ m-1 := by linarith
  simp only [latitudeEigen,moment,mixed,pow_zero,one_mul]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (moment_integrable hd n)
  filter_upwards [coord_ae (m-1)] with y hy
  obtain ⟨h,h'⟩ := base_bounds hu hy
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_pow]
  apply (pow_le_pow_of_le_one (norm_nonneg _) h' hj).trans
  rw [pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) h _

theorem eigen_odd_bound (hm : 13 ≤ m) (hu : t^2 ≤ 2/5)
    {n j : ℕ} (hj : 2*n+1 ≤ j) :
    latitudeEigen m t j ≤ (moment (m-1) n + moment (m-1) (n+1))/2 := by
  have hd : 2 ≤ m-1 := by linarith
  have i := moment_integrable hd n
  have i' := moment_integrable hd (n+1)
  simp only [latitudeEigen,moment,mixed,pow_zero,one_mul]
  rw [← integral_add i i',← integral_div]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((i.fun_add i').div_const 2)
  filter_upwards [coord_ae (m-1)] with y hy
  obtain ⟨h,h'⟩ := base_bounds hu hy
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_pow]
  apply (pow_le_pow_of_le_one (norm_nonneg _) h' hj).trans
  rw [pow_succ,pow_mul]
  have h₁ := pow_le_pow_left₀ (sq_nonneg _) h n
  have h₂ := pow_le_pow_left₀ (sq_nonneg _) h (n+1)
  rw [pow_succ _ n] at h₂
  linarith only [h₁,h₂,mul_nonneg (pow_nonneg (sq_nonneg ‖balancedEigenBase t y‖) n)
    (sq_nonneg (1-‖balancedEigenBase t y‖))]

end

end BorsukParity.Support
