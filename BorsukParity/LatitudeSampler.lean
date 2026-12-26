module

public import BorsukParity.FrameDraw
public import BorsukParity.AxisAlignment
public import BorsukParity.LatitudeSpectrum

@[expose] public section

/-! The joint sample of §14. The two uses of the equatorial coordinate
have identical laws. The final latitude has an independent first
coordinate of law coordLaw 3. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace BorsukParity
noncomputable section
open SphereLaw

namespace SphereLaw
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [Nontrivial E] {d : ℕ}

private theorem in_plane {V : Type} [MeasurableSpace V] {μ : Measure V}
    {p : Directions E} [Nontrivial (plane p)]
    (hd : Module.finrank ℝ E = d) (hd' : 3 ≤ d)
    {f : V → plane p} (h : MeasurePreserving f μ surface) :
    MeasurePreserving (fun v => (f v : E)) μ
      ((fiberLaw p hd (by omega)).map (fun u : TangentDirections p => (u:E))) := by
  refine ⟨measurable_subtype_coe.comp h.measurable, ?_⟩
  have he := congrArg (Measure.map (fun v : plane p => (v:E)))
    (h.map_eq.trans (fiber_plane p hd hd').symm)
  rw [Measure.map_map measurable_subtype_coe h.measurable,
    Measure.map_map measurable_subtype_coe (measurable_flatten p)] at he
  exact he

set_option maxHeartbeats 600000 in
theorem sample_frames (p : Directions E) (hd : Module.finrank ℝ E = d) (hd' : 5 ≤ d)
    {g : E → E} (hg : Measurable g) (hw : ∀ x, 0 < ⟪(p:E),g x⟫_ℝ) :
    HasLatitudeFrames (fiberLaw p hd (by omega)) g (coordLaw 3)
      (coordLaw ((d:ℝ)-2)) d 72 := by
  have hp := plane_rank p hd (by omega)
  have : Nontrivial (plane p) := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  let a := direction (0 : plane p)
  have hm : Module.finrank ℝ (plane p) = d-1 := by omega
  have ha := plane_rank a hm (by omega)
  have : Nontrivial (plane a) := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  have hk : Module.finrank ℝ (plane a) = d-1-1 := by omega
  let l := direction (0 : plane a)
  obtain ⟨b, ℓ, hb, hdecomp⟩ := align p a hg hw
  let X := coordLaw 3
  let Y := coordLaw (↑(d-1-1):ℝ)
  have hdY : 2 ≤ (↑(d-1-1):ℝ) := by exact_mod_cast (show 2 ≤ d-1-1 by omega)
  have : IsProbabilityMeasure X := coord_probability (by norm_num)
  have : IsProbabilityMeasure Y := coord_probability hdY
  let ξ : Measure (Anchor a l) := uniform.prod (fiberLaw l hk (by omega))
  let η := ξ.prod Y
  let f (t : Anchor a l × ℝ) : LatitudeFrame (p:E) g :=
    { U := t.1.1.val
      L := equator (E := plane p) a t.1.1 (b t.1.1)
      B := turn (E := plane p) a.val t.1.1.val (turn l.val (b t.1.1).val (-(t.1.2 : plane a)) : plane a)
      α := t.2
      ℓ := ℓ t.1.1
      normU := t.1.1.property
      normL := equator_unit a _ _
      normB := by
        change ‖turn a.val t.1.1.val (turn l.val (b t.1.1).val (-(t.1.2 : plane a)) : plane a)‖ = 1
        rw [LinearIsometryEquiv.norm_map]
        change ‖turn l.val (b t.1.1).val (-(t.1.2 : plane a))‖ = 1
        rw [LinearIsometryEquiv.norm_map, norm_neg]
        exact t.1.2.property.1
      orthogonal := equator_perp a _ _
      decompose := hdecomp t.1.1 }
  have he (x y : ℝ) (t : Anchor a l × ℝ) :
      latitudeSample (f t).U (f t).L (f t).B (x,y) =
        (tilted (E := plane p) a l b x (t.1,y) : E) := by
    simp only [latitudeSample, f, tilted, equator, draw, latitudeMix, map_add, map_smul,
      Submodule.coe_add, Submodule.coe_smul_of_tower]
    rw [turn_apply (l.property.trans (b t.1.1).property.symm)]
  have ht (x : ℝ) (hx : x^2 ≤ 1) : η.map (tilted (E := plane p) a l b x) = surface :=
    tilted_law a l hb hm (by omega) hk x hx
  have hmY : (d:ℝ)-2 = ↑(d-1-1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d-1), Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
    ring
  rw [hmY]
  have hα : MeasurePreserving Prod.snd η Y := measurePreserving_snd
  refine ⟨_, _, η, inferInstance, f, ?_, ?_, ?_, ?_, ?_⟩
  · have hh : MeasurePreserving Prod.fst ξ uniform := measurePreserving_fst
    have hu : MeasurePreserving (fun t : Anchor a l × ℝ => t.1.1) η uniform :=
      hh.comp measurePreserving_fst
    exact in_plane hd (by omega) (p := p)
      ((measurable_subtype_coe.measurePreserving uniform).comp hu)
  · have hv : MeasurePreserving (tilted (E := plane p) a l b (-0.773)) η surface :=
      ⟨(tilted_meas a l hb).comp measurable_prodMk_left, ht _ (by norm_num)⟩
    rw [show (fun t => (f t).V) = (fun t => (tilted (E := plane p) a l b (-0.773) t : E)) from
      funext fun t => he (-0.773) t.2 t]
    exact in_plane hd (by omega) hv
  · let Z (t : (Anchor a l × ℝ) × ℝ × ℝ) := tilted (E := plane p) a l b t.2.1 (t.1.1,t.2.2)
    have hz : MeasurePreserving Z (η.prod (X.prod Y)) surface :=
      draw_mix (tilted_meas a l hb) ht (coord_ae 3)
    rw [show (fun t : (Anchor a l × ℝ) × ℝ × ℝ =>
        latitudeSample (f t.1).U (f t.1).L (f t.1).B t.2) =
        (fun t => (Z t : E)) from funext fun t => he _ _ _]
    exact in_plane hd (by omega) hz
  · exact hα.integrable_comp_of_integrable (coord_integrable hdY)
  · change (∫ t, t.2^2 ∂η) ≤ _
    rw [show (∫ t, t.2^2 ∂η) = ∫ z : ℝ, z^2 ∂Y by
      have he := integral_map hα.measurable.aemeasurable
        (show AEStronglyMeasurable (fun z : ℝ => z^2) (η.map Prod.snd) by fun_prop)
      rw [hα.map_eq] at he
      exact he.symm, coord_second hdY]
    have hh : 0 < (↑(d-1):ℝ) := by exact_mod_cast (show 0 < d-1 by omega)
    rw [div_le_div_iff₀ (by linarith : 0 < (↑(d-1-1):ℝ)) hh]
    exact_mod_cast (show 1*(d-1) ≤ 72*(d-1-1) by omega)

end SphereLaw

theorem latitude_samplers : HasLatitudeSamplers := by
  intro d hd
  let : NeZero d := ⟨by omega⟩
  intro A p z g _ _ _ _ hc hg
  exact sample_frames p (by simp) hd hg.measurable
    (fun x => lt_of_lt_of_le (by linarith : 0 < latitudeCosine d) (hg.height _ (hg.mem x)))

open Metric Bornology BorsukFormal in
/-- Theorem 15 under the spherical harmonic expansion and its latitude
pair law. The change of latitude, auxiliary coordinate distributions,
support variance and all three cover constructions are included. -/
theorem theorem15_of_spectrum {b : ℝ} (h : ∀ᶠ d in atTop, LatitudeExpansion d)
    (hb : 1.18468 < b) {s : ℕ → ℕ}
    (hs : (fun d => Real.log (s d)) =o[atTop] (fun d => (d : ℝ))) :
    ∀ᶠ d : ℕ in atTop,
      (∃ n : ℕ, (n : ℝ) ≤ b ^ d ∧
        ∀ X : Set (EuclideanSpace ℝ (Fin d)), IsBounded X → 0 < diam X → StrictPartition X n) ∧
      (∃ n : ℕ, (n : ℝ) ≤ b ^ d ∧
        ∀ X : Set (EuclideanSpace ℝ (Fin d)), IsBounded X → 0 < diam X →
          StrictMultiCover X (s d) n) ∧
      (∃ n : ℕ, (n : ℝ) ≤ b ^ d ∧
        ∀ X : Set (EuclideanSpace ℝ (Fin d)), IsCompact X → Convex ℝ X →
          HasConstantWidth X → 0 < diam X →
          ∃ w : Fin n → Directions (EuclideanSpace ℝ (Fin d)), ∀ x ∈ frontier X,
            ∃ i, ∃ t : ℝ, 0 < t ∧ x + t • (w i : EuclideanSpace ℝ (Fin d)) ∈ interior X) :=
  theorem15_of_moments (latitude_hypotheses_of_spectrum h latitude_samplers) hb hs

end
end BorsukParity
