module

public import BorsukParity.PolarIntegral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Spherical disintegration from volume in the unit ball. Write each
point as z p − y, where y is orthogonal to the axis p. Replacing z by
‖y‖t gives a Jacobian ‖y‖. At fixed t the tangent ball shrinks by
(1+t²)^(-1/2), and the Jacobian supplies the final power of this factor. -/

open Set MeasureTheory Metric
open scoped InnerProductSpace ENNReal

namespace BorsukParity

noncomputable section

namespace SphereLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev plane (p : Directions E) := (ℝ ∙ (p : E))ᗮ

theorem perp (p : Directions E) (y : plane p) : ⟪(p : E), (y : E)⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property

private theorem split_norm (p : Directions E) (y : plane p) (z : ℝ) :
    ‖z • (p : E) - (y : E)‖^2 = z^2 + ‖y‖^2 := by
  rw [norm_sub_sq_real, real_inner_smul_left, perp, norm_smul, Real.norm_eq_abs,
    p.property, mul_one, sq_abs, mul_zero, mul_zero, sub_zero]
  rfl

private def splitIso (p : Directions E) : WithLp 2 (plane p × ℝ) ≃ₗᵢ[ℝ] E := by
  let f : WithLp 2 (plane p × ℝ) →ₗᵢ[ℝ] E :=
    { toFun := fun a => a.snd • (p : E) - (a.fst : E)
      map_add' := by
        intro a b
        simp only [WithLp.add_snd, WithLp.add_fst, add_smul, Submodule.coe_add]
        abel
      map_smul' := by
        intro r a
        simp only [WithLp.smul_snd, WithLp.smul_fst, RingHom.id_apply,
          Submodule.coe_smul_of_tower, smul_sub, smul_assoc]
      norm_map' := by
        intro a
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        change ‖a.snd • (p : E) - (a.fst : E)‖^2 = ‖a‖^2
        rw [split_norm, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, add_comm] }
  refine LinearIsometryEquiv.ofSurjective f ?_
  intro x
  let t := ⟪(p : E), x⟫_ℝ
  let y : plane p := ⟨t • (p : E) - x, by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, p.property]
    simp [t]⟩
  exact ⟨WithLp.toLp 2 (y,t), show t • (p : E) - (t • (p : E) - x) = x from sub_sub_cancel _ _⟩

def direction [Nontrivial E] (x : E) : Directions E := by
  classical
  let z := (exists_ne (0 : E)).choose
  have hz : z ≠ 0 := (exists_ne (0 : E)).choose_spec
  let u := if x = 0 then z else x
  have hu : u ≠ 0 := by unfold u; split <;> assumption
  exact ⟨‖u‖⁻¹ • u, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]⟩

theorem direction_coe [Nontrivial E] {x : E} (hx : x ≠ 0) :
    (direction x : E) = ‖x‖⁻¹ • x := by
  simp [direction, hx]

def tangent (p : Directions E) [Nontrivial (plane p)] (y : plane p) :
    TangentDirections p :=
  ⟨((direction y : plane p) : E), (direction y).property, perp p _⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_direction [Nontrivial E] : Measurable (direction (E := E)) := by
  classical
  apply Measurable.subtype_mk
  have h : Measurable (fun x : E => if x = 0 then (exists_ne (0:E)).choose else x) :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id
  exact h.norm.inv.smul h

theorem measurable_tangent (p : Directions E) [Nontrivial (plane p)] :
    Measurable (tangent p) :=
  (measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_direction)).subtype_mk

variable [FiniteDimensional ℝ E]

private theorem split_integral (p : Directions E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ y : plane p, ∫⁻ z : ℝ, f (z • (p : E) - (y : E)) := by
  have he := (splitIso p).measurePreserving.comp (WithLp.volume_preserving_toLp (plane p) ℝ)
  rw [← he.lintegral_comp hf, Measure.volume_eq_prod]
  exact lintegral_prod _ (hf.comp he.measurable).aemeasurable

private theorem scale (r : ℝ) (hr : 0 < r) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * ∫⁻ x, f (r • x) := by
  rw [← lintegral_map hf (measurable_const_smul r), Measure.map_addHaar_smul _ hr.ne',
    lintegral_smul_measure, abs_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]

private theorem cylinder (p : Directions E) {f : E → ℝ≥0∞} (hf : Measurable f)
    [Nontrivial (plane p)] :
    (∫⁻ x, f x) = ∫⁻ t : ℝ, ∫⁻ y : plane p,
      ENNReal.ofReal ‖y‖ * f ((‖y‖*t) • (p : E) - (y : E)) := by
  rw [split_integral p hf]
  conv_rhs => rw [lintegral_lintegral_swap (by apply Measurable.aemeasurable; unfold Function.uncurry; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ne volume (0 : plane p)] with y hy
  have h := scale ‖y‖ (norm_pos_iff.mpr hy)
    (hf.comp (show Measurable (fun z : ℝ => z • (p : E) - (y : E)) by fun_prop))
  simpa only [Function.comp_apply, Module.finrank_self, pow_one, smul_eq_mul,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] using h

variable [Nontrivial E]

def ambient : Measure (Directions E) :=
  (volume.restrict (ball 0 1 : Set E)).map direction

def transverse (p : Directions E) [Nontrivial (plane p)] : Measure (TangentDirections p) :=
  ((volume.restrict (ball 0 1 : Set (plane p))).withDensity
    fun y => ENNReal.ofReal ‖y‖).map (tangent p)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem scaled_point (p : Directions E) [Nontrivial (plane p)]
    (t : ℝ) (y : plane p) (hy : y ≠ 0) :
    let r := (Real.sqrt (1+t^2))⁻¹
    let x := (‖r • y‖*t) • (p : E) - ((r • y : plane p) : E)
    ‖x‖ = ‖y‖ ∧ direction x = meridian p (tangent p y,t) := by
  let r := (Real.sqrt (1+t^2))⁻¹
  let x := (‖r • y‖*t) • (p : E) - ((r • y : plane p) : E)
  let w := meridian p (tangent p y,t)
  have hr : 0 < r := by unfold r; positivity
  have hn := norm_pos_iff.mpr hy
  have hw : x = ‖y‖ • (w : E) := by
    change _ = ‖y‖ • r • (t • (p : E) - ((direction y : plane p) : E))
    rw [direction_coe hy, Submodule.coe_smul_of_tower]
    unfold x
    rw [Submodule.coe_smul_of_tower, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
      show ‖y‖ * r*‖y‖⁻¹ = r by field_simp, show ‖y‖ * r*t = r*‖y‖*t by ring]
  have he : ‖x‖ = ‖y‖ := by rw [hw, norm_smul, Real.norm_eq_abs,
    abs_of_pos hn, w.property, mul_one]
  have hx := norm_ne_zero_iff.mp (he.trans_ne hn.ne')
  refine ⟨he, Subtype.ext ?_⟩
  change (direction x : E) = (w : E)
  rw [direction_coe hx, he, hw, inv_smul_smul₀ hn.ne']

private theorem radius_power (m : ℕ) (t : ℝ) :
    ((Real.sqrt (1+t^2))⁻¹)^m * (Real.sqrt (1+t^2))⁻¹ =
      (1+t^2)^(-((m:ℝ)+1)/2) := by
  rw [← pow_succ, inv_pow, neg_div, Real.rpow_neg (by positivity),
    Real.rpow_div_two_eq_sqrt _ (by positivity), ← Nat.cast_succ, Real.rpow_natCast]

variable {p : Directions E} [Nontrivial (plane p)]

omit [Nontrivial E] in
theorem tangent_integral {s : Set (TangentDirections p)} (hs : MeasurableSet s) :
    transverse p s = ∫⁻ y : plane p, ENNReal.ofReal ‖y‖ *
      (ball (0 : plane p) 1 ∩ tangent p ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  rw [transverse, Measure.map_apply (measurable_tangent p) hs,
    withDensity_apply _ ((measurable_tangent p) hs), Measure.restrict_restrict
      ((measurable_tangent p) hs), inter_comm, ← lintegral_indicator
      (measurableSet_ball.inter ((measurable_tangent p) hs))]
  apply lintegral_congr
  intro y
  simp only [Set.indicator, mul_ite, mul_one, mul_zero]

private theorem fiber {S : Set (Directions E)} (hS : MeasurableSet S)
    (t : ℝ) :
    let f := (ball (0 : E) 1 ∩ direction ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞))
    (∫⁻ y : plane p, ENNReal.ofReal ‖y‖ * f ((‖y‖*t) • (p : E) - (y : E))) =
      ENNReal.ofReal ((1+t^2)^(-((Module.finrank ℝ (plane p) : ℝ)+1)/2)) *
        transverse p ((fun u => meridian p (u,t)) ⁻¹' S) := by
  intro f
  let r := (Real.sqrt (1+t^2))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hf : Measurable f :=
    measurable_const.indicator (measurableSet_ball.inter (measurable_direction hS))
  have hs : MeasurableSet ((fun u => meridian p (u,t)) ⁻¹' S) :=
    ((continuous_meridian p).measurable.comp (measurable_id.prodMk measurable_const)) hS
  rw [scale r hr (f := fun y : plane p =>
    ENNReal.ofReal ‖y‖ * f ((‖y‖*t) • (p : E) - (y : E))) (by fun_prop),
    tangent_integral hs, ← radius_power, ENNReal.ofReal_mul (by positivity),
    mul_assoc, ← lintegral_const_mul' (ENNReal.ofReal r) _ ENNReal.ofReal_ne_top]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ne volume (0 : plane p)] with y hy
  have hp := scaled_point p t y hy
  let x := (‖r • y‖*t) • (p : E) - ((r • y : plane p) : E)
  have hn : ‖x‖ = ‖y‖ := hp.1
  have hdir : direction x = meridian p (tangent p y,t) := hp.2
  change ENNReal.ofReal ‖r • y‖ * f x = ENNReal.ofReal r * _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, ENNReal.ofReal_mul hr.le, mul_assoc]
  have he : x ∈ ball (0 : E) 1 ∩ direction ⁻¹' S ↔
      y ∈ ball (0 : plane p) 1 ∩ tangent p ⁻¹' (fun u => meridian p (u,t)) ⁻¹' S := by
    simp only [mem_inter_iff, mem_ball_zero_iff, hn, mem_preimage, hdir]
  unfold f
  by_cases hx : x ∈ ball (0 : E) 1 ∩ direction ⁻¹' S
  · rw [indicator_of_mem hx, indicator_of_mem (he.mp hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (he.not.mp hx)]

private theorem raw_decomp :
    ((transverse p).prod (cotangentLaw ((Module.finrank ℝ (plane p):ℝ)+1) 2)).map (meridian p) =
      ambient := by
  have : SFinite (transverse p) := by unfold transverse; infer_instance
  have : SFinite (cotangentLaw ((Module.finrank ℝ (plane p):ℝ)+1) 2) := by
    unfold cotangentLaw
    infer_instance
  ext S hS
  have hm := (continuous_meridian p).measurable
  have ht := hm hS
  have ha : MeasurableSet (ball (0 : E) 1 ∩ direction ⁻¹' S) :=
    measurableSet_ball.inter (measurable_direction hS)
  let f := (ball (0 : E) 1 ∩ direction ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator ha
  have he : ambient S = ∫⁻ x, f x := by
    rw [ambient, Measure.map_apply measurable_direction hS,
      Measure.restrict_apply (measurable_direction hS), inter_comm]
    simp only [f, lintegral_indicator ha, lintegral_const, Measure.restrict_apply_univ, one_mul]
  rw [Measure.map_apply hm hS, Measure.prod_apply_symm ht, he, cylinder p hf]
  unfold cotangentLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (measurable_measure_prodMk_right ht)]
  apply lintegral_congr
  intro t
  rw [Pi.mul_apply]
  simp only [show ∀ x : ℝ, 2*x/2 = x by intro x; ring]
  exact (fiber (p := p) hS t).symm

/-- The real normalizing integral for the cotangent coordinate. -/
def mass (d : ℝ) : ℝ := ∫ t : ℝ, (1+t^2)^(-d/2)

theorem mass_eq {d : ℝ} (hd : 2 ≤ d) : cotangentLaw d 2 univ = ENNReal.ofReal (mass d) := by
  have h : (Module.finrank ℝ ℝ : ℝ) < d := by simpa using one_lt_two.trans_le hd
  have hi : Integrable (fun t : ℝ => (1+t^2)^(-d/2)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (integrable_rpow_neg_one_add_norm_sq (μ := volume) h)
  unfold cotangentLaw mass
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun t => by change 0 ≤ (1+t^2)^(-d/2); positivity)]
  simp only [show ∀ x : ℝ, 2*x/2 = x by intro x; ring]

theorem mass_bounds {d : ℝ} (hd : 2 ≤ d) : 0 < mass d ∧ mass d ≤ Real.pi := by
  have h : (Module.finrank ℝ ℝ : ℝ) < d := by simpa using one_lt_two.trans_le hd
  have hi : Integrable (fun t : ℝ => (1+t^2)^(-d/2)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (integrable_rpow_neg_one_add_norm_sq (μ := volume) h)
  unfold mass
  constructor
  · exact (by
      have hc : Continuous (fun t : ℝ => (1+t^2)^(-d/2)) :=
        Continuous.rpow_const (by fun_prop) (fun t => Or.inl (by positivity))
      exact integral_pos_of_integrable_nonneg_nonzero hc
        hi (fun t => by change 0 ≤ (1+t^2)^(-d/2); positivity) (x := (0 : ℝ)) (by simp))
  · rw [← integral_univ_inv_one_add_sq]
    apply integral_mono hi integrable_inv_one_add_sq
    intro x
    change (1+x^2)^(-d/2) ≤ (1+x^2)⁻¹
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)

theorem normalizer_lower {d : ℝ} (hd : 2 ≤ d) : 1/2 ≤ 2 / mass d := by
  obtain ⟨hpos, hle⟩ := mass_bounds hd
  rw [le_div_iff₀ hpos]
  linarith [Real.pi_lt_four]

private theorem normalized_cotangent {d : ℝ} (hd : 2 ≤ d) :
    cotangentLaw d (2 / mass d) = (cotangentLaw d 2 univ)⁻¹ • cotangentLaw d 2 := by
  have hpos := (mass_bounds hd).1
  rw [mass_eq hd, ← ENNReal.ofReal_inv_of_pos hpos]
  unfold cotangentLaw
  rw [← withDensity_smul _ (by fun_prop)]
  congr 1
  funext t
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem cotangent_probability {d : ℝ} (hd : 2 ≤ d) :
    IsProbabilityMeasure (cotangentLaw d (2 / mass d)) := by
  have hpos := (mass_bounds hd).1
  constructor
  rw [normalized_cotangent hd, Measure.smul_apply, smul_eq_mul, mass_eq hd,
    mul_comm, ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top]

def uniform : Measure (Directions E) :=
  ((ambient (E := E)) univ)⁻¹ • ambient

instance uniform_probability : IsProbabilityMeasure (uniform (E := E)) := by
  have he : (ambient (E := E)) univ = volume (ball (0:E) 1) := by
    rw [ambient, Measure.map_apply measurable_direction MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
  constructor
  rw [uniform, Measure.smul_apply, smul_eq_mul, he, mul_comm,
    ENNReal.mul_inv_cancel (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem plane_rank {d : ℕ} (p : Directions E) (hd : Module.finrank ℝ E = d)
    (hd' : 2 ≤ d) : Module.finrank ℝ (plane p) + 1 = d := by
  have : Fact (Module.finrank ℝ E = (d-1) + 1) := ⟨by omega⟩
  have hp : (p : E) ≠ 0 := norm_ne_zero_iff.mp (p.property.trans_ne one_ne_zero)
  rw [plane, Submodule.finrank_orthogonal_span_singleton (n := d-1) hp]
  omega

/-- The tangent component of the factorization, normalized to have mass one. -/
def fiberLaw (p : Directions E) {d : ℕ} (hd : Module.finrank ℝ E = d)
    (hd' : 2 ≤ d) : Measure (TangentDirections p) := by
  have hm := plane_rank p hd hd'
  have : Nontrivial (plane p) := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  exact ((ambient (E := E)) univ)⁻¹ • (cotangentLaw d 2 univ) • transverse p

private theorem fiber_spec (p : Directions E) {d : ℕ}
    (hd : Module.finrank ℝ E = d) (hd' : 2 ≤ d) :
    IsProbabilityMeasure (fiberLaw p hd hd') ∧
      HasCotangentLaw uniform p (fiberLaw p hd hd') d (2 / mass d) := by
  have hm := plane_rank p hd hd'
  have : Nontrivial (plane p) := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  have hdℝ : (2:ℝ) ≤ d := by exact_mod_cast hd'
  have hpos := (mass_bounds hdℝ).1
  have := cotangent_probability hdℝ
  have := finite_cotangentLaw (one_lt_two.trans_le hdℝ) (by norm_num : (0:ℝ) ≤ 2)
  let ν := ((ambient (E := E)) univ)⁻¹ • (cotangentLaw d 2 univ) • transverse p
  have hraw : ((transverse p).prod (cotangentLaw d 2)).map (meridian p) = ambient := by
    have h := raw_decomp (p := p)
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, hm] at h
    exact h
  have h : HasCotangentLaw uniform p ν d (2 / mass d) := by
    unfold HasCotangentLaw ν
    rw [normalized_cotangent hdℝ, Measure.prod_smul_left, Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul (cotangentLaw d 2 univ), mass_eq hdℝ,
      ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top, one_smul,
      Measure.map_smul _ (continuous_meridian p).measurable.aemeasurable, hraw]
    rfl
  refine ⟨⟨?_⟩, h⟩
  have he := congrArg (fun ρ : Measure (Directions E) => ρ univ) h
  change (Measure.map _ _) univ = uniform univ at he
  rw [Measure.map_apply (continuous_meridian p).measurable MeasurableSet.univ, preimage_univ,
    ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := cotangentLaw d (2 / mass d)),
    mul_one, measure_univ (μ := uniform (E := E))] at he
  exact he

instance fiber_probability (p : Directions E) {d : ℕ}
    (hd : Module.finrank ℝ E = d) (hd' : 2 ≤ d) :
    IsProbabilityMeasure (fiberLaw p hd hd') := (fiber_spec p hd hd').1

theorem fiber_cotangent (p : Directions E) {d : ℕ}
    (hd : Module.finrank ℝ E = d) (hd' : 2 ≤ d) :
    HasCotangentLaw uniform p (fiberLaw p hd hd') d (2 / mass d) := (fiber_spec p hd hd').2

theorem axis_factorization (p : Directions E) {d : ℕ}
    (hd : Module.finrank ℝ E = d) (hd' : 2 ≤ d) :
    ∃ ν : Measure (TangentDirections p), IsProbabilityMeasure ν ∧
      HasCotangentLaw uniform p ν d (2 / mass d) :=
  ⟨fiberLaw p hd hd', fiber_spec p hd hd'⟩

/-- The joint law is unchanged on replacing the transverse variable by its negative. -/
theorem fiber_antipodal (p : Directions E) {d : ℕ}
    (hd : Module.finrank ℝ E = d) (hd' : 2 ≤ d) :
    MeasurePreserving (fun u : TangentDirections p => -(u : E)) (fiberLaw p hd hd')
      ((fiberLaw p hd hd').map (fun u : TangentDirections p => (u : E))) := by
  have hm := plane_rank p hd hd'
  have : Nontrivial (plane p) := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  have h₁ : Measurable (fun u : TangentDirections p => -(u : E)) :=
    measurable_subtype_coe.neg
  have h₂ : Measurable (fun u : TangentDirections p => (u : E)) := measurable_subtype_coe
  refine ⟨h₁, ?_⟩
  ext S hS
  simp only [Measure.map_apply h₁ hS, Measure.map_apply h₂ hS, fiberLaw, Measure.smul_apply,
    tangent_integral (h₁ hS), tangent_integral (h₂ hS)]
  have hT : MeasurableSet (ball (0 : plane p) 1 ∩
      tangent p ⁻¹' (fun u : TangentDirections p => (u:E)) ⁻¹' S) :=
    measurableSet_ball.inter ((measurable_tangent p) (h₂ hS))
  have hf : Measurable (fun y : plane p => ENNReal.ofReal ‖y‖ *
      (ball 0 1 ∩ tangent p ⁻¹' (fun u : TangentDirections p => (u:E)) ⁻¹' S).indicator
      (fun _ => (1 : ℝ≥0∞)) y) :=
    measurable_id.norm.ennreal_ofReal.mul (measurable_const.indicator hT)
  conv_rhs => rw [← (Measure.measurePreserving_neg volume).lintegral_comp hf]
  congr 2
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ne volume (0 : plane p)] with y hy
  have ht : (tangent p (-y) : E) = -(tangent p y : E) := by
    change ((direction (-y) : plane p) : E) = -((direction y : plane p) : E)
    rw [direction_coe (neg_ne_zero.mpr hy), direction_coe hy, norm_neg, smul_neg, Submodule.coe_neg]
  have he : y ∈ ball 0 1 ∩ tangent p ⁻¹' (fun u : TangentDirections p => -(u:E)) ⁻¹' S ↔
      -y ∈ ball 0 1 ∩ tangent p ⁻¹' (fun u : TangentDirections p => (u:E)) ⁻¹' S := by
    simp only [mem_inter_iff, mem_ball_zero_iff, mem_preimage, ht, norm_neg]
  simp only [norm_neg]
  by_cases hx : y ∈ ball 0 1 ∩ tangent p ⁻¹' (fun u : TangentDirections p => -(u:E)) ⁻¹' S
  · rw [indicator_of_mem hx, indicator_of_mem (he.mp hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (he.not.mp hx)]

end SphereLaw

/-- A single uniform law on the sphere gives the stated independent
cotangent coordinates simultaneously around every axis. -/
theorem exists_cotangent_law (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {d : ℕ}
    (hd : Module.finrank ℝ E = d) (hd' : 2 ≤ d) :
    ∃ μ : Measure (Directions E), IsProbabilityMeasure μ ∧
      ∃ ν : ∀ p : Directions E, Measure (TangentDirections p),
        (∀ p, IsProbabilityMeasure (ν p)) ∧
        ∀ p, HasCotangentLaw μ p (ν p) d (2 / SphereLaw.mass d) := by
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  choose ν hν h using fun (p : Directions E) => SphereLaw.axis_factorization p hd hd'
  exact ⟨SphereLaw.uniform, inferInstance, ν, hν, h⟩

end
end BorsukParity
