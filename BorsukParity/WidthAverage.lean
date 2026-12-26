module

public import BorsukParity.SphereMoment

@[expose] public section

/-! Comparing the mean width of a finite set on a tangent sphere with
its mean width in the ambient space. Pairing the two opposite transverse
directions at fixed cotangent cancels the axial contribution. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace BorsukParity

open SphereLaw

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E}

def width (K : Set E) (u : E) : ℝ :=
  sSup ((fun a : E × E => ⟪u,a.1-a.2⟫_ℝ) '' (K ×ˢ K))

theorem width_le (hne : K.Nonempty) {u : E} {b : ℝ}
    (h : ∀ x ∈ K, ∀ y ∈ K, ⟪u,x-y⟫_ℝ ≤ b) : width K u ≤ b := by
  apply csSup_le ((hne.prod hne).image _)
  rintro _ ⟨a,ha,rfl⟩
  exact h _ ha.1 _ ha.2

theorem le_width (hf : K.Finite) (u : E) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ⟪u,x-y⟫_ℝ ≤ width K u :=
  le_csSup (((hf.prod hf).image _).bddAbove) ⟨(x,y),⟨hx,hy⟩,rfl⟩

theorem width_nonneg (hf : K.Finite) (hne : K.Nonempty) (u : E) : 0 ≤ width K u := by
  obtain ⟨x,hx⟩ := hne
  simpa only [sub_self,inner_zero_right] using le_width hf u hx hx

theorem continuous_width (hf : K.Finite) (_hne : K.Nonempty) : Continuous (width K) := by
  exact (hf.prod hf).isCompact.continuous_sSup
    (f := fun u : E => fun a : E × E => ⟪u,a.1-a.2⟫_ℝ) (by
      change Continuous (fun p : E × E × E => ⟪p.1,p.2.1-p.2.2⟫_ℝ)
      fun_prop)

/-- A unit test direction cannot give more than the diameter. -/
theorem width_le_diam (hf : K.Finite) (hne : K.Nonempty) {u : E} (hu : ‖u‖ = 1) :
    width K u ≤ Metric.diam K := by
  apply width_le hne
  intro x hx y hy
  have h := real_inner_le_norm u (x-y)
  rw [hu, one_mul, ← dist_eq_norm] at h
  exact h.trans (Metric.dist_le_diam_of_mem hf.isBounded hx hy)

variable [MeasurableSpace E] [BorelSpace E]

theorem integrable_width (hf : K.Finite) (hne : K.Nonempty) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → E}
    (hm : Measurable f) (hu : ∀ x, ‖f x‖ = 1) :
    Integrable (fun x => width K (f x)) μ := by
  refine Integrable.of_bound ((continuous_width hf hne).measurable.comp hm).aestronglyMeasurable
    (Metric.diam K) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (width_nonneg hf hne _)]
  exact width_le_diam hf hne (hu x)

private def gain (t : ℝ) : ℝ := (Real.sqrt (1+t^2))⁻¹

private theorem integrable_gain (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable gain μ := by
  refine Integrable.of_bound (by unfold gain; fun_prop) 1 (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, gain, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by nlinarith))

/-- Multiplying the cotangent density by the transverse contraction
raises the dimension parameter by one. -/
private theorem mean_gain {d : ℝ} (hd : 2 ≤ d) :
    (∫ t, gain t ∂cotangentLaw d (2 / mass d)) = mass (d+1)/mass d := by
  have hp := (mass_bounds hd).1
  rw [cotangentLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    show mass (d+1) = ∫ t : ℝ, (1+t^2)^(-(d+1)/2) from rfl, ← integral_div]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity),
    show -(d+1)/2 = -d/2 + -(1/2) by ring, Real.rpow_add (by positivity),
    Real.rpow_neg (by positivity), Real.rpow_div_two_eq_sqrt 1 (by positivity), Real.rpow_one,
    gain]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem width_opposite (hf : K.Finite) (hne : K.Nonempty) (v u : E) (t : ℝ) :
    2 * gain t * width K u ≤
      width K (gain t • (v-u)) + width K (gain t • (v- -u)) := by
  have hg : 0 < gain t := by unfold gain; positivity
  rw [mul_comm (2*gain t), ← le_div_iff₀ (by positivity)]
  apply width_le hne
  intro x hx y hy
  rw [le_div_iff₀ (by positivity)]
  have h₁ := le_width hf (gain t • (v-u)) hy hx
  have h₂ := le_width hf (gain t • (v- -u)) hx hy
  rw [real_inner_smul_left, inner_sub_left, ← neg_sub x y, inner_neg_right, inner_neg_right] at h₁
  rw [real_inner_smul_left, inner_sub_left, inner_neg_left] at h₂
  linarith only [h₁,h₂]

variable [FiniteDimensional ℝ E] [Nontrivial E]

private theorem transverse_mean (hf : K.Finite) (hne : K.Nonempty)
    (p : Directions E) {d : ℕ} (hd : Module.finrank ℝ E = d) (hd' : 2 ≤ d) (t : ℝ) :
    gain t * (∫ u, width K (u:E) ∂fiberLaw p hd hd') ≤
      ∫ u, width K (meridian p (u,t) : E) ∂fiberLaw p hd hd' := by
  let ν := fiberLaw p hd hd'
  let W (x : E) := width K (gain t • (t • (p:E) - x))
  have hco : Measurable (fun u : TangentDirections p => (u:E)) := measurable_subtype_coe
  have hm : Measurable W := (continuous_width hf hne).measurable.comp
    (show Measurable (fun x : E => gain t • (t • (p:E) - x)) by fun_prop)
  have iw : Integrable (fun u : TangentDirections p => W (u:E)) ν :=
    integrable_width hf hne (f := fun u : TangentDirections p => gain t • (t • (p:E) - (u:E)))
      (by fun_prop) (fun u => (meridian p (u,t)).property)
  have ia := fiber_antipodal p hd hd'
  have iw' : Integrable (fun u : TangentDirections p => W (-(u:E))) ν :=
    ia.integrable_comp_of_integrable
      ((integrable_map_measure hm.aestronglyMeasurable hco.aemeasurable).mpr iw)
  have he : (∫ u, W (-(u:E)) ∂ν) = ∫ u, W (u:E) ∂ν := by
    rw [← integral_map ia.measurable.aemeasurable hm.aestronglyMeasurable,
      ia.map_eq, integral_map hco.aemeasurable hm.aestronglyMeasurable]
  have ik : Integrable (fun u : TangentDirections p => width K (u:E)) ν :=
    integrable_width hf hne hco (fun u => u.property.1)
  have h := integral_mono (ik.const_mul (2*gain t)) (iw.fun_add iw')
    (fun u => width_opposite hf hne (t • (p:E)) u t)
  rw [integral_const_mul, integral_add iw iw', he] at h
  change gain t * (∫ u, width K (u:E) ∂ν) ≤ ∫ u, W (u:E) ∂ν
  linarith only [h]

/-- A tangent mean width, multiplied by the average transverse radius,
is at most the ambient spherical mean width. -/
theorem width_average (hf : K.Finite) (hne : K.Nonempty)
    (p : Directions E) {d : ℕ} (hd : Module.finrank ℝ E = d) (hd' : 2 ≤ d) :
    (mass ((d:ℝ)+1)/mass d) * (∫ u, width K (u:E) ∂fiberLaw p hd hd') ≤
      ∫ w, width K (w:E) ∂(uniform (E := E)) := by
  have hdℝ : (2:ℝ) ≤ d := by exact_mod_cast hd'
  have := cotangent_probability hdℝ
  let ν := fiberLaw p hd hd'
  let ρ := cotangentLaw d (2 / mass d)
  let F (a : TangentDirections p × ℝ) := width K (meridian p a : E)
  have hi : Integrable F (ν.prod ρ) := integrable_width hf hne
    (measurable_subtype_coe.comp (continuous_meridian p).measurable)
    (fun a => (meridian p a).property)
  have hm : Measurable (fun w : Directions E => width K (w:E)) :=
    (continuous_width hf hne).measurable.comp measurable_subtype_coe
  have he := fiber_cotangent p hd hd'
  unfold HasCotangentLaw at he
  rw [← he, integral_map (continuous_meridian p).measurable.aemeasurable hm.aestronglyMeasurable,
    ← mean_gain hdℝ, ← integral_mul_const, integral_prod_symm F hi]
  exact integral_mono ((integrable_gain ρ).mul_const _) hi.integral_prod_right
    (transverse_mean hf hne p hd hd')

namespace SphereLaw

/-- The reciprocal of the mean transverse radius is the factor ρ in §9. -/
theorem width_ratio_two : mass 2 / mass (2+1) = Real.pi/2 := by
  rw [show (2:ℝ)+1 = 3 by norm_num, mass_two, mass_three]

theorem width_ratio_three : mass 3 / mass (3+1) = 4/Real.pi := by
  have h := mass_step (show (2:ℝ) ≤ 2 by norm_num)
  rw [mass_two, show (2:ℝ)+2 = 3+1 by norm_num] at h
  rw [show (2:ℝ)-1 = 1 by norm_num, one_mul] at h
  rw [mass_three, show mass (3+1) = Real.pi/2 by
    rw [eq_div_iff (by norm_num), mul_comm, h]]
  ring

theorem width_ratio_step {d : ℝ} (hd : 2 ≤ d) :
    mass (d+2)/mass (d+2+1) = (1-1/d^2)*(mass d/mass (d+1)) := by
  have hp : 0 < d := by linarith
  have hd' : 2 ≤ d+1 := by linarith
  have hm := (mass_bounds hd').1
  have h₁ : mass (d+2) = (d-1)*mass d/d := by
    rw [eq_div_iff hp.ne', mul_comm, mass_step hd]
  have h₂ : mass (d+2+1) = d*mass (d+1)/(d+1) := by
    rw [show d+2+1 = d+1+2 by ring, eq_div_iff (by positivity), mul_comm, mass_step hd',
      add_sub_cancel_right]
  rw [h₁, h₂]
  field_simp
  ring

end SphereLaw

end
end BorsukParity
