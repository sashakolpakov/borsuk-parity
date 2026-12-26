module

public import BorsukParity.UniformLatitude

@[expose] public section

/-! Choose the axis of the transverse coordinate measurably, using a
fixed reference equator. If the residual vanishes any axis works. -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace BorsukParity.SphereLaw
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem norm_direction [Nontrivial E] (x : E) :
    ‖x‖ • (direction x : E) = x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [direction_coe hx, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]

theorem align (p : Directions E) (a : Directions (plane p))
    [Nontrivial (plane a)] {g : E → E} (hg : Measurable g)
    (hw : ∀ x, 0 < ⟪(p:E),g x⟫_ℝ) :
    ∃ (b : Directions (plane p) → Directions (plane a)) (ℓ : Directions (plane p) → ℝ),
      Measurable b ∧ ∀ u : Directions (plane p),
      let U : E := u.val
      slopeAt (p:E) U (g U) • U + ℓ u • (equator (E := plane p) a u (b u) : E) =
        (⟪(p:E),g U⟫_ℝ)⁻¹ • g U - p.val := by
  let U (u : Directions (plane p)) : E := u.val
  have hu : Measurable U := measurable_subtype_coe.comp measurable_subtype_coe
  let r (u) := (⟪(p:E),g (U u)⟫_ℝ)⁻¹ • g (U u) - p.val -
    slopeAt (p:E) (U u) (g (U u)) • U u
  have hr : Measurable r := by
    have hi := (continuous_fst.inner (𝕜 := ℝ) continuous_snd :
      Continuous (fun t : E × E => ⟪t.1,t.2⟫_ℝ)).measurable
    have h₁ : Measurable (fun u => ⟪(p:E),g (U u)⟫_ℝ) :=
      hi.comp (measurable_const.prodMk (hg.comp hu))
    have h₂ : Measurable (fun u => ⟪U u,g (U u)⟫_ℝ) :=
      hi.comp (hu.prodMk (hg.comp hu))
    exact ((h₁.inv.smul (hg.comp hu)).sub measurable_const).sub ((h₂.div h₁).smul hu)
  have hrp (u) : r u ∈ plane p := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    have he : ⟪(p:E),U u⟫_ℝ = 0 := perp p _
    unfold r
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, he, real_inner_self_eq_norm_sq, p.property,
      inv_mul_cancel₀ (hw (U u)).ne']
    ring
  let v (u) : plane p := ⟨r u, hrp u⟩
  have hv : Measurable v := hr.subtype_mk
  have hrv (u : Directions (plane p)) : ⟪u.val, v u⟫_ℝ = 0 := by
    change ⟪U u, r u⟫_ℝ = 0
    have he : ⟪U u,(p:E)⟫_ℝ = 0 := by rw [real_inner_comm]; exact perp p _
    have hn : ‖U u‖ = 1 := u.property
    unfold r
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      he, real_inner_self_eq_norm_sq, hn, slopeAt, div_eq_inv_mul]
    ring
  let R (u : Directions (plane p)) := turn a.val u.val
  have hh (u) : R u (v u) ∈ plane a := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    have he : R u a.val = u.val := turn_apply (a.property.trans u.property.symm)
    have he' : R u (R u a.val) = a.val := Submodule.reflection_reflection _ _
    calc
      _ = ⟪R u (R u a.val), R u (v u)⟫_ℝ := by rw [he']
      _ = 0 := by rw [(R u).inner_map_map, he, hrv]
  let w (u) : plane a := ⟨R u (v u), hh u⟩
  have hm : Measurable w :=
    (turn_meas measurable_const measurable_subtype_coe hv).subtype_mk
  refine ⟨fun u => direction (w u), fun u => ‖w u‖, measurable_direction.comp hm, ?_⟩
  intro u
  have he : ‖w u‖ • equator (E := plane p) a u (direction (w u)) = v u := by
    change ‖w u‖ • R u ((direction (w u)).val : plane p) = v u
    rw [← map_smul, ← Submodule.coe_smul_of_tower, norm_direction]
    exact Submodule.reflection_reflection _ _
  have he' := congrArg (fun z : plane p => (z:E)) he
  change ‖w u‖ • (equator (E := plane p) a u (direction (w u)) : E) = r u at he'
  dsimp only
  rw [he']
  unfold r U
  abel

end
end BorsukParity.SphereLaw
