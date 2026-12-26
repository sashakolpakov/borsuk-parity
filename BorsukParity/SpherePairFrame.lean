module

public import BorsukParity.UniformLatitude

@[expose] public section

/-! Two-vector test frames. A rotation-invariant random orthonormal
frame sends any ordered pair to a random pair on its simultaneous
rotation orbit, including the degenerate cases of a line or the origin. -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace BorsukParity.SphereLaw
noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Choose an axis, then an independent direction in a fixed reference equator. -/
abbrev FrameInput (a : Directions E) := Directions E × Directions (plane a)

def frame (a : Directions E) (z : FrameInput a) : E × E :=
  ((z.1:E), equator a z.1 z.2)

theorem turn_second (u v : Directions E) : turn u.val v.val v.val = u.val := by
  have h : turn u.val v.val u.val = v.val := turn_apply (u.property.trans v.property.symm)
  exact (congrArg (turn u.val v.val) h.symm).trans (Submodule.reflection_reflection _ _)

private theorem move_perp {a : Directions E} (b c : Directions (plane a)) :
    ∃ R : E ≃ₗᵢ[ℝ] E, R a.val = a.val ∧ R (b.val:E) = (c.val:E) := by
  refine ⟨turn (b.val:E) (c.val:E), ?_, turn_apply (b.property.trans c.property.symm)⟩
  apply Submodule.reflection_mem_subspace_eq_self
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  rw [real_inner_comm, inner_sub_right, perp, perp, sub_self]

private theorem split_axes [Nontrivial E] (x y : E)
    [Nontrivial (plane (direction x))] :
    ∃ (b : Directions (plane (direction x))) (r s t : ℝ),
      x = r • (direction x:E) ∧ y = s • (direction x:E) + t • (b.val:E) := by
  let u := direction x
  let s := ⟪u.val,y⟫_ℝ
  let v : plane u := ⟨y - s • u.val, by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, u.property]
    simp [s]⟩
  refine ⟨direction v, ‖x‖, s, ‖v‖, ?_, ?_⟩
  · by_cases hx : x = 0
    · simp [hx]
    rw [direction_coe hx, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]
  have hv : ‖v‖ • (direction v : plane u) = v := by
    by_cases h : v = 0
    · simp [h]
    rw [direction_coe h, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
  change y = s • u.val + ‖v‖ • ((direction v : plane u):E)
  rw [← Submodule.coe_smul_of_tower, hv]
  exact (add_sub_cancel _ _).symm

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (a : Directions E) [Nontrivial (plane a)]

omit [Nontrivial (plane a)] in
theorem frame_meas : Measurable (frame a) :=
  (measurable_subtype_coe.comp measurable_fst).prodMk (equator_meas a)

private theorem frame_transport (R : E ≃ₗᵢ[ℝ] E) (u : Directions E) :
    uniform.map (fun v => Prod.map R R (frame a (u,v))) =
    uniform.map (fun v => frame a (rotate R u,v)) := by
  let P := turn a.val u.val
  let Q := turn a.val (R u)
  let T := (P.trans R).trans Q.symm
  have hP : P a.val = u.val := turn_apply (a.property.trans u.property.symm)
  have hQ : Q a.val = R u := turn_apply (a.property.trans (rotate R u).property.symm)
  have hT : T a.val = a.val := by
    change Q.symm (R (P a.val)) = a.val
    rw [hP, ← hQ, Q.symm_apply_apply]
  obtain ⟨S, hS⟩ := plane_rotation a T hT
  have hq : Measurable (fun v => frame a (rotate R u,v)) :=
    (frame_meas a).comp measurable_prodMk_left
  conv_rhs => rw [← uniform_rotate S, Measure.map_map hq (rotate_meas S)]
  congr 1
  funext v
  change (R u, R (P (v.val:E))) = (R u, Q (S v.val : E))
  rw [hS, show T v.val = Q.symm (R (P (v.val:E))) from rfl, Q.apply_symm_apply]

variable [Nontrivial E]

abbrev frameSource := (uniform.prod uniform : Measure (FrameInput a))

theorem frame_rotate (R : E ≃ₗᵢ[ℝ] E) :
    (frameSource a).map (Prod.map R R ∘ frame a) = (frameSource a).map (frame a) := by
  let f := Prod.map (rotate R) (id : Directions (plane a) → Directions (plane a))
  have hf : Measurable f := (rotate_meas R).prodMap measurable_id
  have he : (frameSource a).map f = frameSource a := by
    rw [← Measure.map_prod_map _ _ (rotate_meas R) measurable_id, uniform_rotate, Measure.map_id]
  refine (map_prod_exchange ((R.continuous.measurable.prodMap R.continuous.measurable).comp
    (frame_meas a)) ((frame_meas a).comp hf) (frame_transport a R)).trans ?_
  rw [← Measure.map_map (frame_meas a) hf, he]

/-- A simultaneous rotation of two test vectors with no choice of
measurable orthogonal matrices required for the two-vector transport. -/
theorem test_frame {m : ℕ} (hd : Module.finrank ℝ E = m) (hm : 3 ≤ m)
    (x y : E) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (T : Ω → E × E),
      IsProbabilityMeasure μ ∧ Measurable T ∧
      (∀ z, ∃ R : E ≃ₗᵢ[ℝ] E, T z = (R x, R y)) ∧
      ∀ R : E ≃ₗᵢ[ℝ] E, μ.map (Prod.map R R ∘ T) = μ.map T := by
  let b := direction x
  have hdim := plane_rank b hd (by omega)
  have : Nontrivial (plane (direction x)) := (Module.finrank_pos_iff (R := ℝ)).mp (by
    change 0 < Module.finrank ℝ (plane b); omega)
  obtain ⟨c,r,s,t,hx,hy⟩ := split_axes x y
  let L (z : E × E) := (r • z.1, s • z.1 + t • z.2)
  have hL : Measurable L := by unfold L; fun_prop
  refine ⟨FrameInput b, inferInstance, frameSource b, L ∘ frame b, inferInstance,
    hL.comp (frame_meas b), ?_, ?_⟩
  · intro z
    obtain ⟨R,hR,hc⟩ := move_perp c z.2
    let U := turn b.val z.1.val
    have hb : U b.val = z.1.val := turn_apply (b.property.trans z.1.property.symm)
    have h₁ : (R.trans U) x = r • (z.1:E) := by
      calc
        _ = (R.trans U) (r • b.val) := congrArg (R.trans U) hx
        _ = _ := by rw [map_smul]; congr 1; exact (congrArg U hR).trans hb
    have h₂ : (R.trans U) y = s • (z.1:E) + t • equator b z.1 z.2 := by
      calc
        _ = (R.trans U) (s • b.val + t • (c.val:E)) := congrArg (R.trans U) hy
        _ = _ := by
          rw [map_add, map_smul, map_smul]
          rw [show (R.trans U) b.val = z.1.val from (congrArg U hR).trans hb,
            show (R.trans U) (c.val:E) = equator b z.1 z.2 from congrArg U hc]
    exact ⟨R.trans U, Prod.ext h₁.symm h₂.symm⟩
  · intro R
    have he : Prod.map R R ∘ (L ∘ frame b) = L ∘ (Prod.map R R ∘ frame b) := by
      funext z
      simp [L]
    rw [he, ← Measure.map_map hL
      ((R.continuous.measurable.prodMap R.continuous.measurable).comp (frame_meas b)),
      frame_rotate, Measure.map_map hL (frame_meas b)]

end
end BorsukParity.SphereLaw
