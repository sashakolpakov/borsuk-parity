module

public import BorsukParity.Balanced
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-! The local probability and cap bounds for the target intervals in §14.
Here r is their common half-width, set to 1/(d−1) in the paper. -/

open Set MeasureTheory Filter

namespace BorsukParity

variable {d K a b r x y u : ℝ}

/-- Integrating on a short interval gives a one-sided lower bound for the
cap tail. The support value u need only be bounded from above by x. -/
theorem balancedCap_interval_lower (hd : 1 < d) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hx : 0 ≤ x) (hu : u ≤ x) (hb : 1 + (x+r)^2 ≤ b) :
    K * r * b ^ (-(d/2)) ≤ balancedCap d K u := by
  let f (t : ℝ) := K * (1+t^2)^(-d/2)
  have hi : Integrable f := by
    have h : (Module.finrank ℝ ℝ : ℝ) < d := by simpa using hd
    simpa only [f, Real.norm_eq_abs, sq_abs] using
      (integrable_rpow_neg_one_add_norm_sq (μ := volume) h).const_mul K
  have hlo (t : ℝ) (ht : t ∈ Ioc x (x+r)) : K * b ^ (-(d/2)) ≤ f t := by
    have htb : 1 + t^2 ≤ b := (add_le_add_right
      (pow_le_pow_left₀ (hx.trans ht.1.le) ht.2 2) _).trans hb
    unfold f
    rw [neg_div]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) htb (by linarith)) hK
  have hl := setIntegral_ge_of_const_le_real measurableSet_Ioc
    (measure_Ioc_lt_top.ne) hlo hi.integrableOn
  rw [Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left, mul_right_comm K] at hl
  exact hl.trans (setIntegral_mono_set hi.integrableOn
    (ae_of_all _ fun t => mul_nonneg hK (Real.rpow_nonneg (by positivity) _))
    (ae_of_all _ fun _ ht => hu.trans_lt ht.1))

/-- The Y density is C (1−t²)^((d−5)/2). A lower bound for its base
on the interval suffices, with no derivative estimate near the ends. -/
theorem latitude_coordinate_lower (hd : 5 ≤ d) (hK : 1/2 ≤ K) (hr : 0 ≤ r)
    (ha : 0 < a) (hy : a⁻¹ ≤ 1 - (|y|+r)^2) :
    r * a ^ (-(d/2)) ≤ ∫ t in Icc (y-r) (y+r), K * (1-t^2)^((d-5)/2) := by
  let f (t : ℝ) := K * (1-t^2)^((d-5)/2)
  have hi : IntegrableOn f (Icc (y-r) (y+r)) := by
    have hc : Continuous f := continuous_const.mul
      ((continuous_const.sub (continuous_id'.pow 2)).rpow_const
        (fun _ => Or.inr (by linarith)))
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have hlo (t : ℝ) (ht : t ∈ Icc (y-r) (y+r)) : (1/2) * a ^ (-(d/2)) ≤ f t := by
    have ht' : |t| ≤ |y| + r := by
      obtain ⟨hl,hr'⟩ := ht
      rw [abs_le]
      constructor <;> linarith only [hl, hr', le_abs_self y, neg_le_abs y]
    have hl : a⁻¹ ≤ 1-t^2 :=
      hy.trans (sub_le_sub_left (by simpa using pow_le_pow_left₀ (abs_nonneg t) ht' 2) _)
    have hp : 0 < 1-t^2 := (inv_pos.mpr ha).trans_le hl
    unfold f
    rw [Real.rpow_neg_eq_inv_rpow]
    exact mul_le_mul hK ((Real.rpow_le_rpow (inv_pos.mpr ha).le hl (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_ge hp (by nlinarith) (by linarith)))
      (by positivity) (by linarith)
  have hl := setIntegral_ge_of_const_le_real measurableSet_Icc
    isCompact_Icc.measure_ne_top hlo hi
  rw [Real.volume_real_Icc_of_le (by linarith)] at hl
  exact le_trans (le_of_eq (by ring)) hl

/-- Independence of the X and Y coordinates gives the square of the
half-width as the prefactor in the target probability. -/
theorem latitude_target_probability (hd : 5 ≤ d) (hK : 1/2 ≤ K) (hr : 0 ≤ r)
    (ha : 0 < a) (hy : a⁻¹ ≤ 1 - (|y|+r)^2)
    {X Y : Measure ℝ} [IsProbabilityMeasure X] [IsProbabilityMeasure Y]
    (hx : X.real (Icc (x-r) (x+r)) = r)
    (hY : Y.real (Icc (y-r) (y+r)) =
      ∫ t in Icc (y-r) (y+r), K * (1-t^2)^((d-5)/2)) :
    r^2 * a ^ (-(d/2)) ≤ (X.prod Y).real (Icc (x-r) (x+r) ×ˢ Icc (y-r) (y+r)) := by
  rw [measureReal_prod_prod, hx, hY, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (latitude_coordinate_lower hd hK hr ha hy) hr

/-- Averaging the cap over the target rectangle. The same widths in the
two sampling coordinates and the cap integral cost K r³ in total. -/
theorem latitude_target_integral {C : ℝ} (hd : 5 ≤ d) (hC : 1/2 ≤ C) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (ha : 0 < a) (hy : a⁻¹ ≤ 1 - (|y|+r)^2)
    {X Y : Measure ℝ} [IsProbabilityMeasure X] [IsProbabilityMeasure Y]
    (hx : X.real (Icc (x-r) (x+r)) = r)
    (hY : Y.real (Icc (y-r) (y+r)) =
      ∫ t in Icc (y-r) (y+r), C * (1-t^2)^((d-5)/2))
    (hu : 0 ≤ u) (hb : 1 + (u+r)^2 ≤ b)
    {h : ℝ × ℝ → ℝ} (hi : Integrable (fun t => balancedCap d K (h t)) (X.prod Y))
    (hs : ∀ t ∈ Icc (x-r) (x+r) ×ˢ Icc (y-r) (y+r), h t ≤ u) :
    K * r^3 * (a*b) ^ (-(d/2)) ≤ ∫ t, balancedCap d K (h t) ∂X.prod Y := by
  have hp := latitude_target_probability hd hC hr ha hy hx hY
  have hsub : Icc (x-r) (x+r) ×ˢ Icc (y-r) (y+r) ⊆
      {t | K * r * b ^ (-(d/2)) ≤ balancedCap d K (h t)} :=
    fun t ht => balancedCap_interval_lower (by linarith) hK hr hu (hs t ht) hb
  have hb' : 0 < b := (by positivity : 0 < 1 + (u+r)^2).trans_le hb
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun t => balancedCap_nonneg hK (h t)) hi (K * r * b ^ (-(d/2)))
  apply le_trans _ ((mul_le_mul_of_nonneg_left (hp.trans (measureReal_mono hsub))
    (by positivity)).trans hm)
  rw [Real.mul_rpow ha.le hb'.le]
  exact le_of_eq (by ring)

end BorsukParity
