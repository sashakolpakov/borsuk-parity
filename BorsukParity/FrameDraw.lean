module

public import BorsukParity.UniformLatitude
public import BorsukParity.SphereMoment

@[expose] public section

/-! Reassemble the coordinate law with its conditional sphere. The final
latitude sample uses a fresh coordinate for the same residual direction. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace BorsukParity.SphereLaw
noncomputable section

theorem replace_coordinate {Ω : Type*} [MeasurableSpace Ω]
    (η : Measure Ω) [IsProbabilityMeasure η]
    (X Y : Measure ℝ) [IsProbabilityMeasure X] [IsProbabilityMeasure Y] :
    MeasurePreserving (fun t : (Ω × ℝ) × ℝ × ℝ => (t.2.1, t.1.1, t.2.2))
      ((η.prod Y).prod (X.prod Y)) (X.prod (η.prod Y)) := by
  have h₁ : MeasurePreserving Prod.fst (η.prod Y) η := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.swap (η.prod (X.prod Y)) ((X.prod Y).prod η) :=
    Measure.measurePreserving_swap
  have h₃ : MeasurePreserving Prod.swap (Y.prod η) (η.prod Y) := Measure.measurePreserving_swap
  exact ((MeasurePreserving.id X).prod h₃).comp ((measurePreserving_prodAssoc X Y η).comp
    (h₂.comp (h₁.prod (MeasurePreserving.id _))))

theorem draw_mix {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {η : Measure Ω} [IsProbabilityMeasure η] {X Y : Measure ℝ}
    [IsProbabilityMeasure X] [IsProbabilityMeasure Y] {ρ : Measure E}
    {F : ℝ → Ω × ℝ → E} (hf : Measurable (Function.uncurry F))
    (h : ∀ x, x^2 ≤ 1 → (η.prod Y).map (F x) = ρ)
    (hx : ∀ᵐ x ∂X, x^2 ≤ 1) :
    MeasurePreserving (fun t : (Ω × ℝ) × ℝ × ℝ => F t.2.1 (t.1.1, t.2.2))
      ((η.prod Y).prod (X.prod Y)) ρ := by
  suffices he : MeasurePreserving (Function.uncurry F) (X.prod (η.prod Y)) ρ from
    he.comp (replace_coordinate η X Y)
  refine ⟨hf, ?_⟩
  ext S hS
  rw [Measure.map_apply hf hS, Measure.prod_apply (hf hS)]
  conv_rhs => rw [← mul_one (ρ S), ← measure_univ (μ := X), ← lintegral_const]
  apply lintegral_congr_ae
  filter_upwards [hx] with x hxi
  exact (Measure.map_apply (hf.comp measurable_prodMk_left) hS).symm.trans
    (congrArg (fun m : Measure E => m S) (h x hxi))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [Nontrivial E] {d : ℕ}

/-- A point on the reference sphere, obtained by choosing the coordinate
along the axis l, and a uniform point in its equator. -/
def draw (l : Directions E) (t : TangentDirections l × ℝ) : E :=
  latitudeMix t.2 l.val (-(t.1 : E))

omit [Nontrivial E] in
theorem draw_meas (l : Directions E) : Measurable (draw l) := by
  unfold draw latitudeMix
  fun_prop

theorem draw_law (l : Directions E) (hd : Module.finrank ℝ E = d) (hd' : 2 ≤ d) :
    ((fiberLaw l hd hd').prod (coordLaw d)).map (draw l) = surface := by
  have hc := cotangent_probability (show (2:ℝ) ≤ d by exact_mod_cast hd')
  have hh := fiber_cotangent l hd hd'
  unfold HasCotangentLaw at hh
  let f : TangentDirections l × ℝ → TangentDirections l × ℝ := Prod.map id cosine
  have hf : Measurable f := measurable_id.prodMap measurable_cosine
  have he : (draw l ∘ f) = (fun u : Directions E => (u:E)) ∘ meridian l := by
    funext t
    have hs : Real.sqrt (1-cosine t.2 ^ 2) = (Real.sqrt (1+t.2^2))⁻¹ := by
      rw [cosine, div_pow, Real.sq_sqrt (by positivity),
        show 1 - t.2^2/(1+t.2^2) = (1+t.2^2)⁻¹ by field_simp; ring, Real.sqrt_inv]
    change cosine t.2 • (l:E) + Real.sqrt (1-cosine t.2 ^ 2) • (-(t.1:E)) =
      (Real.sqrt (1+t.2^2))⁻¹ • (t.2 • (l:E) - (t.1:E))
    rw [hs, smul_sub, smul_smul, cosine, div_eq_inv_mul, smul_neg, sub_eq_add_neg]
  have hm := Measure.map_prod_map (fiberLaw l hd hd') (cotangentLaw d (2 / mass d))
    (measurable_id (α := TangentDirections l)) measurable_cosine
  rw [Measure.map_id] at hm
  rw [coordLaw, hm, Measure.map_map (draw_meas l) hf, he, surface, ← hh,
    Measure.map_map measurable_subtype_coe (continuous_meridian l).measurable]

variable (a : Directions E) [Nontrivial (plane a)] (l : Directions (plane a))

abbrev Anchor := Directions E × TangentDirections l

def tilted (b : Directions E → Directions (plane a)) (x : ℝ)
    (t : Anchor a l × ℝ) : E :=
  latitudeMix x t.1.1.val (turn a.val t.1.1.val
    (turn l.val (b t.1.1).val (draw l (t.1.2,t.2)) : plane a))

omit [Nontrivial E] [Nontrivial (plane a)] in
theorem tilted_meas {b : Directions E → Directions (plane a)} (hb : Measurable b) :
    Measurable (Function.uncurry (tilted a l b)) := by
  have h := draw_meas l
  unfold Function.uncurry tilted
  apply Measurable.add
  · exact measurable_fst.smul (by fun_prop)
  · refine Measurable.smul (by fun_prop) ?_
    apply turn_meas measurable_const (by fun_prop)
    apply Measurable.comp measurable_subtype_coe
    apply turn_meas measurable_const (by fun_prop)
    exact h.comp (by fun_prop)

theorem tilted_law {b : Directions E → Directions (plane a)} (hb : Measurable b)
    (hd : Module.finrank ℝ E = d) (hd' : 3 ≤ d)
    (hm : Module.finrank ℝ (plane a) = d-1) (x : ℝ) (hx : x^2 ≤ 1) :
    ((uniform.prod (fiberLaw l hm (by omega))).prod (coordLaw ↑(d-1))).map
      (tilted a l b x) = surface := by
  let ν := fiberLaw l hm (by omega)
  let Y := coordLaw (↑(d-1):ℝ)
  have : IsProbabilityMeasure Y := coord_probability (by exact_mod_cast (show 2 ≤ d-1 by omega))
  let f (z : Directions E × TangentDirections l × ℝ) :=
    latitudeMix x z.1.val (turn a.val z.1.val (turn l.val (b z.1).val (draw l z.2) : plane a))
  have h₀ : Measurable (tilted a l b x) := (tilted_meas a l hb).comp measurable_prodMk_left
  have hf : Measurable f :=
    h₀.comp (MeasurableEquiv.prodAssoc.symm.measurable)
  let g (z : Directions E × Directions (plane a)) := lat a x z
  have he : (uniform.prod (ν.prod Y)).map f = (uniform.prod uniform).map g := by
    ext S hS
    rw [Measure.map_apply hf hS, Measure.map_apply (lat_meas a x) hS,
      Measure.prod_apply (hf hS), Measure.prod_apply ((lat_meas a x) hS)]
    apply lintegral_congr
    intro u
    let R := turn l.val (b u).val
    let F (v : plane a) := latitudeMix x u.val (turn a.val u.val (R v : plane a))
    have hF : Measurable F := by unfold F latitudeMix; fun_prop
    have hv : (ν.prod Y).map (draw l) = surface := draw_law l hm (by omega)
    have hu := uniform_rotate R
    have ha := congrArg (Measure.map F) hv
    rw [Measure.map_map hF (draw_meas l), surface, Measure.map_map hF measurable_subtype_coe] at ha
    have hu' := congrArg (Measure.map (fun v => g (u,v))) hu
    have hg : Measurable (fun v => g (u,v)) := (lat_meas a x).comp measurable_prodMk_left
    rw [Measure.map_map hg (rotate_meas R)] at hu'
    have hk : (ν.prod Y).map (fun v => f (u,v)) =
        uniform.map (fun v => g (u,v)) := ha.trans hu'
    exact (Measure.map_apply (hf.comp measurable_prodMk_left) hS).symm.trans
      ((congrArg (fun m : Measure E => m S) hk).trans
        (Measure.map_apply ((lat_meas a x).comp measurable_prodMk_left) hS))
  have H := measurePreserving_prodAssoc (uniform (E := E)) ν Y
  exact (Measure.map_map hf H.measurable).symm.trans
    ((congrArg (Measure.map f) H.map_eq).trans (he.trans (lat_uniform a hd (by omega) hx)))

end
end BorsukParity.SphereLaw
