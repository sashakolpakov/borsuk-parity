module

public import BorsukParity.SphereSymmetry
public import BorsukParity.LatitudeShift

@[expose] public section

/-! Sampling a latitude of fixed cosine about a random axis preserves
uniformity. Reflections give a measurable way to transport one reference
equator to each possible new axis. -/

open Set MeasureTheory
open scoped InnerProductSpace

namespace BorsukParity.SphereLaw
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def equator (a u : Directions E) (v : Directions (plane a)) : E :=
  turn a.val u.val (v.val : E)

theorem equator_unit (a u : Directions E) (v : Directions (plane a)) :
    ‖equator a u v‖ = 1 := ((turn a.val u.val).norm_map _).trans v.property

theorem equator_perp (a u : Directions E) (v : Directions (plane a)) :
    ⟪u.val, equator a u v⟫_ℝ = 0 := by
  let R := turn a.val u.val
  have hu : R a.val = u.val := turn_apply (a.property.trans u.property.symm)
  change ⟪u.val, R (v.val : E)⟫_ℝ = 0
  rw [← hu, R.inner_map_map, perp]

theorem mix_unit {x : ℝ} (hx : x^2 ≤ 1) {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hp : ⟪u,v⟫_ℝ = 0) :
    ‖latitudeMix x u v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [latitudeMix, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    hp, norm_smul, norm_smul, hu, hv, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.mpr hx)]
  ring

theorem map_mix (R : E ≃ₗᵢ[ℝ] E) (x : ℝ) (u v : E) :
    R (latitudeMix x u v) = latitudeMix x (R u) (R v) := by
  simp [latitudeMix]

theorem plane_rotation (a : Directions E) (R : E ≃ₗᵢ[ℝ] E) (ha : R a.val = a.val) :
    ∃ S : plane a ≃ₗᵢ[ℝ] plane a, ∀ v : plane a, (S v : E) = R v := by
  have hp (T : E ≃ₗᵢ[ℝ] E) (hT : T a.val = a.val) (v : plane a) :
      T (v:E) ∈ plane a := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [← hT, T.inner_map_map, perp]
  let S : plane a →ₗᵢ[ℝ] plane a :=
    { toFun := fun v => ⟨R v, hp R ha v⟩
      map_add' := fun x y => Subtype.ext (map_add R (x:E) (y:E))
      map_smul' := fun c v => Subtype.ext (map_smul R c (v:E))
      norm_map' := fun v => R.norm_map _ }
  have hsur : Function.Surjective S := by
    intro v
    have ha' : R.symm a.val = a.val := R.symm_apply_eq.mpr ha.symm
    exact ⟨⟨R.symm v, hp R.symm ha' v⟩, Subtype.ext (R.apply_symm_apply (v:E))⟩
  exact ⟨LinearIsometryEquiv.ofSurjective S hsur, fun _ => rfl⟩

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [Nontrivial E] (a : Directions E) [Nontrivial (plane a)] {d : ℕ}

def lat (x : ℝ) (z : Directions E × Directions (plane a)) :=
  latitudeMix x (z.1:E) (equator a z.1 z.2)

omit [Nontrivial E] [Nontrivial (plane a)] in
theorem equator_meas : Measurable (fun z : Directions E × Directions (plane a) =>
    equator a z.1 z.2) :=
  turn_meas measurable_const (measurable_subtype_coe.comp measurable_fst)
    (measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_snd))

omit [Nontrivial E] [Nontrivial (plane a)] in
theorem lat_meas (x : ℝ) : Measurable (lat a x) :=
  (measurable_const.smul (measurable_subtype_coe.comp measurable_fst)).add
    (measurable_const.smul (equator_meas a))

omit [Nontrivial E] in
private theorem lat_rotate (R : E ≃ₗᵢ[ℝ] E) (u : Directions E) (x : ℝ) :
    uniform.map (fun v => R (lat a x (u,v))) =
    uniform.map (fun v => lat a x (rotate R u, v)) := by
  let P := turn a.val u.val
  let Q := turn a.val (R u)
  let T := (P.trans R).trans Q.symm
  have hP : P a.val = u.val := turn_apply (a.property.trans u.property.symm)
  have hQ : Q a.val = R u := turn_apply (a.property.trans (rotate R u).property.symm)
  have hT : T a.val = a.val := by
    change Q.symm (R (P a.val)) = a.val
    rw [hP, ← hQ, Q.symm_apply_apply]
  obtain ⟨S, hS⟩ := plane_rotation a T hT
  have hq : Measurable (fun v => lat a x (rotate R u,v)) :=
    (lat_meas a x).comp measurable_prodMk_left
  conv_rhs => rw [← uniform_rotate S, Measure.map_map hq (rotate_meas S)]
  congr 1
  funext v
  change R (latitudeMix x (u:E) (P (v.val:E))) =
    latitudeMix x (R u) (Q (S v.val : E))
  rw [map_mix, hS]
  rw [show T v.val = Q.symm (R (P (v.val:E))) from rfl, Q.apply_symm_apply]

theorem lat_uniform (hd : Module.finrank ℝ E = d) (hd' : 2 ≤ d)
    {x : ℝ} (hx : x^2 ≤ 1) :
    (uniform.prod uniform).map (lat a x) = surface := by
  have h := lat_meas a x
  apply invariant_surface hd hd'
  · apply (ae_map_iff h.aemeasurable (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
    exact Filter.Eventually.of_forall fun z =>
      mix_unit hx z.1.property (equator_unit _ _ _) (equator_perp _ _ _)
  intro R
  rw [Measure.map_map R.continuous.measurable h]
  let f := Prod.map (rotate R) (id : Directions (plane a) → Directions (plane a))
  have hf : Measurable f := (rotate_meas R).prodMap measurable_id
  have he : (uniform.prod uniform).map f = uniform.prod uniform := by
    rw [← Measure.map_prod_map _ _ (rotate_meas R) measurable_id, uniform_rotate, Measure.map_id]
  refine (map_prod_exchange (R.continuous.measurable.comp h) (h.comp hf)
    (fun u => lat_rotate a R u x)).trans ?_
  rw [← Measure.map_map h hf, he]

end
end BorsukParity.SphereLaw
