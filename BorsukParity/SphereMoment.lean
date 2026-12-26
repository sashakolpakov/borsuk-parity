module

public import BorsukParity.SphereLatitude

@[expose] public section

/-! Integrating the derivative of t(1+t²)^(-d/2) gives a two-step recurrence
for both the normalizing integral and the cap tails. The mass recurrence also
gives the exact second moment of a spherical coordinate. -/

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace BorsukParity.SphereLaw

noncomputable section

variable {d : ℝ}

private def w (d t : ℝ) := (1+t^2)^(-d/2)

private theorem iw (hd : 2 ≤ d) : Integrable (w d) := by
  have h : (Module.finrank ℝ ℝ : ℝ) < d := by simpa using one_lt_two.trans_le hd
  change Integrable (fun t : ℝ => (1+t^2)^(-d/2))
  simpa only [Real.norm_eq_abs, sq_abs] using
    (integrable_rpow_neg_one_add_norm_sq (μ := volume) h)

private theorem w_step (d t : ℝ) : w (d+2) t = w d t / (1+t^2) := by
  unfold w
  rw [show -(d+2)/2 = -d/2-1 by ring, Real.rpow_sub_one (by positivity)]

private theorem w_deriv (d t : ℝ) : HasDerivAt (fun x => x * w d x)
    (d * w (d+2) t - (d-1)*w d t) t := by
  have hs : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2*t) t := by
    simpa using ((hasDerivAt_id' t).pow 2).const_add 1
  rw [w_step]
  unfold w
  convert! (hasDerivAt_id' t).mul (hs.rpow_const (p := -d/2) (Or.inl (by positivity))) using 1
  rw [Real.rpow_sub_one (by positivity : 1+t^2 ≠ 0)]
  field_simp
  ring

private theorem w_vanish (hd : 2 ≤ d) : Tendsto (fun t => t * w d t) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
  · filter_upwards [eventually_gt_atTop 0] with t ht
    unfold w
    positivity
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have h : w d t ≤ (1+t^2)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
    apply (mul_le_mul_of_nonneg_left h ht.le).trans
    field_simp
    linarith

theorem mass_two : mass 2 = Real.pi := by
  unfold mass
  simp only [show -(2:ℝ)/2 = -1 by norm_num, Real.rpow_neg_one, integral_univ_inv_one_add_sq]

theorem mass_step (hd : 2 ≤ d) : d * mass (d+2) = (d-1) * mass d := by
  have hbot : Tendsto (fun t => t * w d t) atBot (𝓝 0) := by
    simpa only [Function.comp_def, w, neg_sq, neg_mul, neg_neg, neg_zero] using
      ((w_vanish hd).comp tendsto_neg_atBot_atTop).neg
  have h₁ := (iw (show 2 ≤ d+2 by linarith)).const_mul d
  have h₂ := (iw hd).const_mul (d-1)
  have h := integral_of_hasDerivAt_of_tendsto (w_deriv d) (h₁.sub h₂) hbot (w_vanish hd)
  simp only [integral_sub h₁ h₂, integral_const_mul, sub_zero] at h
  exact sub_eq_zero.mp h

theorem cap_step (hd : 2 ≤ d) (K t : ℝ) :
    (d-1) * balancedCap d K t =
      K * t * (1+t^2)^(-d/2) + d * balancedCap (d+2) K t := by
  have h₁ := (iw (show 2 ≤ d+2 by linarith)).const_mul d
  have h₂ := (iw hd).const_mul (d-1)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t)
    (f' := fun x => d * w (d+2) x - (d-1) * w d x)
    (fun x _ => w_deriv d x) (h₁.sub h₂).integrableOn (w_vanish hd)
  rw [integral_sub h₁.integrableOn h₂.integrableOn,
    integral_const_mul, integral_const_mul] at h
  unfold w at h
  unfold balancedCap
  rw [integral_const_mul, integral_const_mul]
  linarith only [congrArg (fun a => K * a) h]

theorem coord_ae (d : ℝ) : ∀ᵐ t ∂coordLaw d, t^2 ≤ 1 := by
  apply ae_map_iff measurable_cosine.aemeasurable (measurableSet_le (measurable_id.pow_const (2:ℕ)) measurable_const : MeasurableSet {t : ℝ | t^2 ≤ 1}) |>.mpr
  exact Eventually.of_forall fun t => by
    have h : cosine t ∈ Ioo (-1) 1 := by rw [← cosine_range]; exact mem_range_self _
    nlinarith [h.1,h.2]

theorem coord_integrable (hd : 2 ≤ d) : Integrable (fun t => t^2) (coordLaw d) := by
  have := coord_probability hd
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [coord_ae d] with t ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] using ht

theorem coord_second (hd : 2 ≤ d) : (∫ t : ℝ, t^2 ∂coordLaw d) = 1/d := by
  have := coord_probability hd
  have hp := (mass_bounds hd).1
  have h : (∫ t : ℝ, 1-t^2 ∂coordLaw d) = (1/mass d) * mass (d+2) := by
    rw [coordLaw, integral_map measurable_cosine.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun t : ℝ => 1-t^2) _),
      cotangentLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      show mass (d+2) = ∫ t : ℝ, (1+t^2)^(-(d+2)/2) from rfl, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity), cosine, div_pow,
      Real.sq_sqrt (by positivity), show -(d+2)/2 = -d/2-1 by ring,
      Real.rpow_sub_one (by positivity : 1+t^2 ≠ 0)]
    field_simp
    ring
  rw [integral_sub (integrable_const _) (coord_integrable hd),
    integral_const, probReal_univ, one_smul] at h
  have hd' : 0 < d := by linarith
  rw [show (∫ t : ℝ, t^2 ∂coordLaw d) = 1 - (1/mass d)*mass (d+2) by linarith only [h]]
  field_simp
  linarith only [mass_step hd]

end
end BorsukParity.SphereLaw
