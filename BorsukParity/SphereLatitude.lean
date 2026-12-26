module

public import BorsukParity.SphereLaw
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

/-! Scalar coordinates of a random direction. Projecting the meridian onto
the axis sends t to t/√(1+t²). This gives the one-dimensional laws of both
additional coordinates used for the latitude estimate. -/

open Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace BorsukParity.SphereLaw

noncomputable section

def cosine (t : ℝ) : ℝ := t / Real.sqrt (1+t^2)

private theorem deriv_cosine (t : ℝ) :
    HasDerivAt cosine ((1+t^2)^(-(3:ℝ)/2)) t := by
  have hs : 0 < Real.sqrt (1+t^2) := by positivity
  have h := (hasDerivAt_id' t).div
    ((((hasDerivAt_id' t).pow 2).const_add 1).sqrt (by dsimp; positivity)) hs.ne'
  unfold cosine
  convert h using 1
  rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_div_two_eq_sqrt _ (by positivity),
    show (3:ℝ) = ↑(3:ℕ) from by norm_num, Real.rpow_natCast]
  norm_num
  field_simp
  nlinarith only [Real.sq_sqrt (show 0 ≤ 1+t^2 by positivity)]

theorem measurable_cosine : Measurable cosine := by unfold cosine; fun_prop

private theorem cosine_sq (t : ℝ) : 1 - cosine t ^ 2 = (1+t^2)⁻¹ := by
  rw [cosine, div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem cosine_range : range cosine = Ioo (-1) 1 := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    have h := (cosine_sq t).trans_gt (by positivity)
    exact ⟨by nlinarith, by nlinarith⟩
  intro hx
  obtain ⟨ha,hb⟩ := hx
  have h : 0 < 1-x^2 := by nlinarith
  have h' : 0 < Real.sqrt (1-x^2) := by positivity
  refine ⟨x / Real.sqrt (1-x^2), ?_⟩
  rw [cosine, div_pow, Real.sq_sqrt h.le, show 1+x^2/(1-x^2) = (1-x^2)⁻¹ by field_simp; ring,
    Real.sqrt_inv]
  field_simp

/-- Distribution of any fixed unit coordinate on the sphere in dimension d. -/
def coordLaw (d : ℝ) : Measure ℝ :=
  (cotangentLaw d (2 / mass d)).map cosine

variable {d r : ℝ}

theorem coord_probability (hd : 2 ≤ d) : IsProbabilityMeasure (coordLaw d) := by
  have := cotangent_probability hd
  constructor
  rw [coordLaw, Measure.map_apply measurable_cosine MeasurableSet.univ, preimage_univ, measure_univ]

theorem coord_map {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (p : Directions E) {n : ℕ} (hn : Module.finrank ℝ E = n) (hn' : 2 ≤ n) :
    uniform.map (fun x : Directions E => ⟪(p:E), (x:E)⟫_ℝ) = coordLaw n := by
  obtain ⟨ν,hν,hlaw⟩ := axis_factorization p hn hn'
  have := cotangent_probability (show (2:ℝ) ≤ n by exact_mod_cast hn')
  have hi : Measurable (fun x : Directions E => ⟪(p:E), (x:E)⟫_ℝ) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have he : (fun x : Directions E => ⟪(p:E), (x:E)⟫_ℝ) ∘ meridian p = cosine ∘ Prod.snd := by
    funext a
    simp only [Function.comp_apply, meridian, real_inner_smul_right, inner_sub_right,
      real_inner_self_eq_norm_sq, p.property, a.1.property.2, cosine]
    ring
  unfold HasCotangentLaw at hlaw
  rw [← hlaw, Measure.map_map hi (continuous_meridian p).measurable,
    he, ← Measure.map_map measurable_cosine measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul]
  rfl

private theorem density (t d : ℝ) :
    |(1+t^2)^(-(3:ℝ)/2)| * (1 / mass d * (1 - cosine t ^ 2)^((d-3)/2)) =
      2 / mass d * (1+t^2)^(-d/2) / 2 := by
  rw [abs_of_pos (by positivity), cosine_sq, ← Real.rpow_neg_eq_inv_rpow, mul_left_comm,
    ← Real.rpow_add (by positivity), show -(3:ℝ)/2 + -((d-3)/2) = -d/2 by ring]
  ring

theorem coord_real (hd : 2 ≤ d) {s : Set ℝ} (hs : MeasurableSet s) (h : s ⊆ Ioo (-1) 1) :
    (coordLaw d).real s = ∫ x in s, 1 / mass d * (1-x^2)^((d-3)/2) := by
  have hi : Function.Injective cosine :=
    (strictMono_of_hasDerivAt_pos (f' := fun t => (1+t^2)^(-(3:ℝ)/2))
      deriv_cosine (fun _ => by positivity)).injective
  have hp := (mass_bounds hd).1
  have he := integral_image_eq_integral_abs_deriv_smul
    (f' := fun t => (1+t^2)^(-(3:ℝ)/2)) (measurable_cosine hs)
    (fun t _ => (deriv_cosine t).hasDerivWithinAt) hi.injOn
    (fun x => 1 / mass d * (1-x^2)^((d-3)/2))
  rw [image_preimage_eq_inter_range, cosine_range, inter_eq_self_of_subset_left h] at he
  rw [he, coordLaw, Measure.real, Measure.map_apply measurable_cosine hs, ← Measure.real_def,
    cotangentLaw, withDensity_real_apply_eq_integral _ _ (measurable_cosine hs).nullMeasurableSet]
  · apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      dsimp only
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, density]
  · exact (by fun_prop : Measurable (fun t : ℝ =>
      ENNReal.ofReal (2 / mass d * (1 + t^2)^(-d/2) / 2))).aemeasurable
  · exact Eventually.of_forall fun _ _ => ENNReal.ofReal_lt_top

/-- Integrate a continuous test against the coordinate density on the
open diameter. Neither pole has positive probability. -/
theorem coord_continuous_integral (hd : 2 ≤ d) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ y, f y ∂coordLaw d) = ∫ y in Ioo (-1:ℝ) 1,
      (1 / mass d * (1-y^2)^((d-3)/2)) * f y := by
  have hi : Function.Injective cosine :=
    (strictMono_of_hasDerivAt_pos (f' := fun t => (1+t^2)^(-(3:ℝ)/2))
      deriv_cosine (fun _ => by positivity)).injective
  have he := integral_image_eq_integral_abs_deriv_smul
    (s := (univ : Set ℝ)) (f' := fun t => (1+t^2)^(-(3:ℝ)/2)) MeasurableSet.univ
    (fun t _ => (deriv_cosine t).hasDerivWithinAt) hi.injOn
    (fun x => (1 / mass d * (1-x^2)^((d-3)/2)) * f x)
  rw [image_univ, cosine_range, setIntegral_univ] at he
  have hp := (mass_bounds hd).1
  rw [he,coordLaw,integral_map measurable_cosine.aemeasurable hf.aestronglyMeasurable,
    cotangentLaw,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc _ _ (f (cosine t)), density, ENNReal.toReal_ofReal (by positivity :
    0 ≤ 2 / mass d * (1 + t^2)^(-d/2) / 2)]

private theorem coord_three {s : Set ℝ} (hs : MeasurableSet s) (h : s ⊆ Ioo (-1) 1) :
    (coordLaw 3).real s = volume.real s * (1 / mass 3) := by
  rw [coord_real (by norm_num) hs h]
  simp

theorem mass_three : mass 3 = 2 := by
  have := cotangent_probability (show (2:ℝ) ≤ 3 by norm_num)
  have hp := (mass_bounds (show (2:ℝ) ≤ 3 by norm_num)).1
  have he := coord_three measurableSet_Ioo (Subset.refl _)
  have hr : cosine ⁻¹' Ioo (-1) 1 = univ := by rw [← cosine_range, preimage_range]
  rw [coordLaw, Measure.real, Measure.map_apply measurable_cosine measurableSet_Ioo, hr,
    measure_univ, ENNReal.toReal_one, Real.volume_real_Ioo_of_le (by norm_num)] at he
  field_simp at he
  linarith

theorem coord_lower (hd : 3 ≤ d) : 1/2 ≤ 1 / mass d := by
  have hd' : 2 ≤ d := by linarith
  apply one_div_le_one_div_of_le (mass_bounds hd').1
  have hi (a : ℝ) (ha : 2 ≤ a) : Integrable (fun t : ℝ => (1+t^2)^(-a/2)) := by
    have h : (Module.finrank ℝ ℝ : ℝ) < a := by simpa using one_lt_two.trans_le ha
    simpa only [Real.norm_eq_abs, sq_abs] using
      (integrable_rpow_neg_one_add_norm_sq (μ := volume) h)
  rw [← mass_three]
  exact integral_mono (hi _ hd') (hi _ (by norm_num))
    (fun _ => Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith))

theorem coordX (hr : 0 < r) (hr' : r ≤ 0.00001) (x : ℝ) (hx : |x| ≤ 0.9) :
    (coordLaw 3).real (Icc (x-r) (x+r)) = r := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  have h : Icc (x-r) (x+r) ⊆ Ioo (-1) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [coord_three measurableSet_Icc h, Real.volume_real_Icc_of_le (by linarith), mass_three]
  ring

theorem coordY (hd : 5 ≤ d) (hr' : r ≤ 0.00001) (v : ℝ) (hv : |v| ≤ 0.5) :
    (coordLaw (d-2)).real (Icc (v-r) (v+r)) =
      ∫ t in Icc (v-r) (v+r), 1 / mass (d-2) * (1-t^2)^((d-5)/2) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hv
  have h : Icc (v-r) (v+r) ⊆ Ioo (-1) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [coord_real (by linarith) measurableSet_Icc h, show d-2-3 = d-5 by ring]

end
end BorsukParity.SphereLaw
