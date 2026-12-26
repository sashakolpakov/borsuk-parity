module

public import BorsukParity.SphereLatitude
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section

/-! Rotation invariance and uniqueness of the uniform distribution.
For uniqueness, test a random vector against an independent uniform
axis. Conditioning on the axis or on the vector gives the same law for
each scalar projection, which determines the measure. -/

open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal

namespace BorsukParity.SphereLaw
noncomputable section

theorem map_prod_fixed {U V T : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace T] {μ : Measure U} {ν : Measure V} [IsProbabilityMeasure μ] [SFinite ν]
    {f : U × V → T} (hf : Measurable f) {ρ : Measure T}
    (h : ∀ u, ν.map (fun v => f (u,v)) = ρ) : (μ.prod ν).map f = ρ := by
  ext S hS
  rw [Measure.map_apply hf hS, Measure.prod_apply (hf hS)]
  have he (u) : ν (Prod.mk u ⁻¹' f ⁻¹' S) = ρ S :=
    (Measure.map_apply (hf.comp measurable_prodMk_left) hS).symm.trans
      (congrArg (fun m : Measure T => m S) (h u))
  simp_rw [he, lintegral_const, measure_univ, mul_one]

theorem map_prod_exchange {U V T : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace T] {μ : Measure U} {ν : Measure V} [SFinite μ] [SFinite ν]
    {f g : U × V → T} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ u, ν.map (fun v => f (u,v)) = ν.map (fun v => g (u,v))) :
    (μ.prod ν).map f = (μ.prod ν).map g := by
  ext S hS
  rw [Measure.map_apply hf hS, Measure.map_apply hg hS, Measure.prod_apply (hf hS),
    Measure.prod_apply (hg hS)]
  apply lintegral_congr
  intro u
  exact (Measure.map_apply (hf.comp measurable_prodMk_left) hS).symm.trans
    ((congrArg (fun m : Measure T => m S) (h u)).trans
      (Measure.map_apply (hg.comp measurable_prodMk_left) hS))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def turn (a b : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (a-b))ᗮ.reflection

theorem turn_apply {a b : E} (h : ‖a‖ = ‖b‖) : turn a b a = b :=
  Submodule.reflection_sub h

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem measurable_turn : Measurable (fun t : E × E × E => turn t.1 t.2.1 t.2.2) := by
  simp only [turn, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    Algebra.algebraMap_self_apply]
  have hi : Measurable (fun t : E × E × E => ⟪t.1 - t.2.1, t.2.2⟫_ℝ) :=
    (show Continuous _ by fun_prop).measurable
  fun_prop

set_option maxHeartbeats 600000 in
theorem turn_meas {Ω : Type*} [MeasurableSpace Ω] {a b v : Ω → E}
    (ha : Measurable a) (hb : Measurable b) (hv : Measurable v) :
    Measurable (fun x => turn (a x) (b x) (v x)) := by
  have h := (measurable_turn (E := E)).comp (ha.prodMk (hb.prodMk hv))
  simp only [Function.comp_def] at h
  exact h

variable [Nontrivial E] {d : ℕ}

def surface : Measure E := uniform.map (fun u : Directions E => (u:E))

instance surface_prob : IsProbabilityMeasure (surface (E := E)) := by
  constructor
  rw [surface, Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ, measure_univ]

theorem uniform_proj (hd : Module.finrank ℝ E = d) (hd' : 2 ≤ d)
    (t : E) : surface.map (fun x : E => ⟪x,t⟫_ℝ) =
      (coordLaw d).map (fun z => ‖t‖ * z) := by
  rw [surface, Measure.map_map (by fun_prop) measurable_subtype_coe,
    ← coord_map (direction t) hd hd', Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply]
  by_cases ht : t = 0
  · simp [ht]
  rw [direction_coe ht, real_inner_smul_left, ← mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr ht), one_mul, real_inner_comm]

theorem invariant_surface {μ : Measure E} [IsProbabilityMeasure μ]
    (hd : Module.finrank ℝ E = d) (hd' : 2 ≤ d)
    (hn : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hi : ∀ R : E ≃ₗᵢ[ℝ] E, μ.map R = μ) : μ = surface := by
  have proj (t : E) : μ.map (fun x => ⟪x,t⟫_ℝ) =
      (coordLaw d).map (fun z => ‖t‖ * z) := by
    let F (p : Directions E × E) := ⟪p.2, ‖t‖ • (p.1 : E)⟫_ℝ
    have hF : Measurable F := by unfold F; fun_prop
    have h₁ : (uniform.prod μ).map F = μ.map (fun x => ⟪x,t⟫_ℝ) := by
      apply map_prod_fixed hF
      intro u
      let R := turn t (‖t‖ • (u:E))
      have ht : R t = ‖t‖ • (u:E) := turn_apply (by
        rw [norm_smul, Real.norm_eq_abs, abs_norm, u.property, mul_one])
      have he := congrArg (Measure.map (fun x => ⟪x, ‖t‖ • (u:E)⟫_ℝ)) (hi R)
      rw [Measure.map_map (by fun_prop) R.continuous.measurable] at he
      refine he.symm.trans ?_
      congr 1
      funext x
      simp only [Function.comp_apply, ← ht, R.inner_map_map]
    rw [← h₁, ← Measure.prod_swap, Measure.map_map hF measurable_swap]
    ext S hS
    rw [Measure.map_apply (hF.comp measurable_swap) hS,
      Measure.prod_apply ((hF.comp measurable_swap) hS)]
    conv_rhs => rw [← mul_one ((Measure.map _ _) S), ← measure_univ (μ := μ), ← lintegral_const]
    apply lintegral_congr_ae
    filter_upwards [hn] with x hx
    have he := uniform_proj hd hd' (‖t‖ • x)
    rw [norm_smul, Real.norm_eq_abs, abs_norm, hx, mul_one, surface,
      Measure.map_map (by fun_prop) measurable_subtype_coe] at he
    rw [← he, Measure.map_apply (by fun_prop) hS]
    congr 1
    ext u
    change ⟪x, ‖t‖ • (u:E)⟫_ℝ ∈ S ↔ ⟪(u:E), ‖t‖ • x⟫_ℝ ∈ S
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
  apply Measure.ext_of_charFun
  funext t
  have h (ν : Measure E) : charFun ν t = charFun (ν.map (fun x => ⟪x,t⟫_ℝ)) (1:ℝ) := by
    simpa using charFun_map_eq_charFun_map_inner_one (μ := ν) measurable_id.aemeasurable t
  rw [h μ, h surface, proj, uniform_proj hd hd']

def rotate (R : E ≃ₗᵢ[ℝ] E) (x : Directions E) : Directions E :=
  ⟨R x, (R.norm_map x).trans x.property⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem rotate_meas (R : E ≃ₗᵢ[ℝ] E) : Measurable (rotate R) :=
  (R.continuous.measurable.comp measurable_subtype_coe).subtype_mk

theorem uniform_rotate (R : E ≃ₗᵢ[ℝ] E) :
    uniform.map (rotate R) = uniform := by
  have hm := rotate_meas R
  have hball : R ⁻¹' ball (0:E) 1 = ball 0 1 := by ext; simp
  have hμ := R.measurePreserving.restrict_preimage (measurableSet_ball (x := (0:E)) (ε := 1))
  rw [hball] at hμ
  unfold uniform ambient
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_map hm measurable_direction]
  congr 1
  conv_rhs => rw [← hμ.map_eq, Measure.map_map measurable_direction R.continuous.measurable]
  apply Measure.map_congr
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0:E))] with x hx
  apply Subtype.ext
  simp only [Function.comp_apply, rotate, direction_coe hx, direction_coe (show R x ≠ 0 by simpa using hx), R.norm_map, map_smul]

def flatten (p : Directions E) (u : TangentDirections p) : plane p :=
  ⟨u, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr u.property.2⟩

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem measurable_flatten (p : Directions E) : Measurable (flatten p) :=
  measurable_subtype_coe.subtype_mk

theorem fiber_plane (p : Directions E) [Nontrivial (plane p)]
    (hd : Module.finrank ℝ E = d) (hd' : 3 ≤ d) :
    (fiberLaw p hd (by omega)).map (flatten p) = surface := by
  have hm := plane_rank p hd (by omega)
  apply invariant_surface (d := d-1) (by omega) (by omega)
  · exact (ae_map_iff (measurable_flatten p).aemeasurable
      (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
      (Filter.Eventually.of_forall fun x => x.property.1)
  intro R
  have h₂ := measurable_flatten p
  have h₁ := R.continuous.measurable.comp h₂
  rw [Measure.map_map R.continuous.measurable h₂]
  ext S hS
  simp only [Measure.map_apply h₁ hS, Measure.map_apply h₂ hS, fiberLaw,
    Measure.smul_apply, tangent_integral (h₁ hS), tangent_integral (h₂ hS)]
  have hT : MeasurableSet (ball (0 : plane p) 1 ∩
      tangent p ⁻¹' flatten p ⁻¹' S) :=
    measurableSet_ball.inter ((measurable_tangent p) (h₂ hS))
  have hf : Measurable (fun y : plane p => ENNReal.ofReal ‖y‖ *
      (ball 0 1 ∩ tangent p ⁻¹' flatten p ⁻¹' S).indicator
      (fun _ => (1 : ℝ≥0∞)) y) :=
    measurable_id.norm.ennreal_ofReal.mul (measurable_const.indicator hT)
  conv_rhs => rw [← R.measurePreserving.lintegral_comp hf]
  congr 2
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ne volume (0 : plane p)] with y hy
  have ht : flatten p (tangent p (R y)) = R (flatten p (tangent p y)) := by
    change (direction (R y) : plane p) = R (direction y : plane p)
    have hry : R y ≠ 0 := by simpa using hy
    rw [direction_coe hry, direction_coe hy, R.norm_map, map_smul]
  have he : y ∈ ball 0 1 ∩ tangent p ⁻¹' (R ∘ flatten p) ⁻¹' S ↔
      R y ∈ ball 0 1 ∩ tangent p ⁻¹' flatten p ⁻¹' S := by
    simp only [mem_inter_iff, mem_ball_zero_iff, mem_preimage, ht, R.norm_map, Function.comp_apply]
  simp only [R.norm_map]
  by_cases hx : y ∈ ball 0 1 ∩ tangent p ⁻¹' (R ∘ flatten p) ⁻¹' S
  · rw [indicator_of_mem hx, indicator_of_mem (he.mp hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (he.not.mp hx)]

end
end BorsukParity.SphereLaw
