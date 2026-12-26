module

public import BorsukParity.UniformLatitude
public import BorsukParity.SphereMoment

@[expose] public section

/-! Conditional moments on a latitude. Project the test vector back into
the reference equator. Its length there is the square root of the
squared length minus the squared axial component. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace BorsukParity.SphereLaw
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (a : Directions E) [Nontrivial (plane a)] {m : ℕ}

theorem equator_projection (hd : Module.finrank ℝ E = m) (hm : 3 ≤ m)
    (u : Directions E) (w : E) :
    uniform.map (fun v => ⟪equator a u v, w⟫_ℝ) =
    (coordLaw ((m:ℝ)-1)).map (fun y => Real.sqrt (‖w‖^2 - ⟪(u:E),w⟫_ℝ^2) * y) := by
  let P := turn a.val u.val
  have hP : P a.val = u.val := turn_apply (a.property.trans u.property.symm)
  let b := ⟪(u:E),w⟫_ℝ
  have hb : ⟪(a:E),P.symm w⟫_ℝ = b := by
    rw [← P.inner_map_map, hP, P.apply_symm_apply]
  let z : plane a := ⟨P.symm w - b • (a:E), by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_right, hb, real_inner_smul_right, real_inner_self_eq_norm_sq, a.property]
    ring⟩
  have hn : ‖z‖ = Real.sqrt (‖w‖^2 - ⟪(u:E),w⟫_ℝ^2) := by
    have hz : ‖z‖^2 = ‖w‖^2 - b^2 := by
      change ‖P.symm w - b • (a:E)‖^2 = _
      rw [norm_sub_sq_real, P.symm.norm_map, norm_smul, a.property, mul_one, Real.norm_eq_abs,
        sq_abs, real_inner_smul_right, real_inner_comm, hb]
      ring
    rw [← show ‖z‖^2 = ‖w‖^2 - ⟪(u:E),w⟫_ℝ^2 from hz, Real.sqrt_sq (norm_nonneg _)]
  have he (v : Directions (plane a)) : ⟪equator a u v,w⟫_ℝ = ⟪v.val,z⟫_ℝ := by
    change ⟪P (v.val:E),w⟫_ℝ = ⟪(v.val:E),P.symm w - b • (a:E)⟫_ℝ
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm (a:E) (v.val:E), perp, mul_zero,
      sub_zero, ← P.inner_map_map (v.val:E) (P.symm w), P.apply_symm_apply]
  have hr := plane_rank a hd (by omega)
  have h := uniform_proj (E := plane a) (d := m-1) (by omega) (by omega) z
  rw [surface, Measure.map_map (by fun_prop) measurable_subtype_coe, hn,
    Nat.cast_sub (by omega), Nat.cast_one] at h
  simp_rw [he]
  exact h

theorem equator_integral (hd : Module.finrank ℝ E = m) (hm : 3 ≤ m)
    (u : Directions E) (w : E) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ v, f ⟪equator a u v,w⟫_ℝ ∂uniform) =
      ∫ y, f (Real.sqrt (‖w‖^2 - ⟪(u:E),w⟫_ℝ^2) * y) ∂coordLaw ((m:ℝ)-1) := by
  have hv : Continuous (fun v : Directions (plane a) => equator a u v) := by
    unfold equator
    fun_prop
  have hi : Measurable (fun v => ⟪equator a u v,w⟫_ℝ) :=
    (hv.inner continuous_const).measurable
  rw [← integral_map hi.aemeasurable hf.aestronglyMeasurable, equator_projection a hd hm,
    integral_map (by fun_prop) hf.aestronglyMeasurable]

theorem lat_powers (hd : Module.finrank ℝ E = m) (hm : 3 ≤ m)
    (q : ℝ) (u : Directions E) (w : E) (j : ℕ) :
    (∫ v, ⟪lat a q (u,v),w⟫_ℝ^j ∂uniform) =
      ∫ y, (q*⟪(u:E),w⟫_ℝ + Real.sqrt (1-q^2)*Real.sqrt (‖w‖^2-⟪(u:E),w⟫_ℝ^2)*y)^j
        ∂coordLaw ((m:ℝ)-1) := by
  have h := equator_integral a hd hm u w
    (fun s => (q*⟪(u:E),w⟫_ℝ + Real.sqrt (1-q^2)*s)^j) (by fun_prop)
  simpa only [lat, latitudeMix, inner_add_left, real_inner_smul_left, mul_assoc] using h

theorem lat_second (hd : Module.finrank ℝ E = m) (hm : 3 ≤ m)
    {q : ℝ} (hq : q^2 ≤ 1) (u : Directions E) (w : E) (hw : ‖w‖ ≤ 3) :
    (∫ v, ⟪lat a q (u,v) - q • (u:E),w⟫_ℝ^2 ∂uniform) ≤ 9*(1-q^2)/((m:ℝ)-1) := by
  have h := equator_integral a hd hm u w (fun s => (Real.sqrt (1-q^2)*s)^2) (by fun_prop)
  have hdim : 2 ≤ (m:ℝ)-1 := by
    have : (3:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hsq : ⟪(u:E),w⟫_ℝ^2 ≤ ‖w‖^2 := by
    have hi := abs_real_inner_le_norm (u:E) w
    rw [u.property,one_mul] at hi
    exact sq_le_sq.mpr (hi.trans_eq (abs_of_nonneg (norm_nonneg _)).symm)
  have hpos := sub_nonneg.mpr hq
  simp only [lat, latitudeMix, add_sub_cancel_left, real_inner_smul_left]
  rw [h]
  simp only [mul_pow, Real.sq_sqrt hpos, Real.sq_sqrt (sub_nonneg.mpr hsq)]
  rw [integral_const_mul, integral_const_mul, coord_second hdim]
  have hp : 0 < (m:ℝ)-1 := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_left
    (show ‖w‖^2 - ⟪(u:E),w⟫_ℝ^2 ≤ 9 by nlinarith [norm_nonneg w]) hpos]

end
end BorsukParity.SphereLaw
