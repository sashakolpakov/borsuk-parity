module

public import BorsukParity.SpherePair
public import BorsukParity.VectorSpectrum

@[expose] public section

/-! First and second moments at a fixed latitude. Polarization of
the equatorial second moment gives the covariance against any two
vectors, including vectors chosen as functions of the first point. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace BorsukParity.SphereLaw
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (b : Directions E) [Nontrivial (plane b)] {m : ℕ}

private theorem eq_integrable (u : Directions E) (w : E) :
    Integrable (fun v => ⟪equator b u v,w⟫_ℝ) uniform ∧
    Integrable (fun v => ⟪equator b u v,w⟫_ℝ^2) uniform := by
  have hc : Continuous (fun v : Directions (plane b) => ⟪equator b u v,w⟫_ℝ) := by
    unfold equator
    fun_prop
  have hn (v) : ‖⟪equator b u v,w⟫_ℝ‖ ≤ ‖w‖ :=
    (norm_inner_le_norm (𝕜 := ℝ) _ _).trans_eq (by rw [equator_unit, one_mul])
  exact ⟨Integrable.of_bound hc.aestronglyMeasurable _ (Eventually.of_forall hn),
    Integrable.of_bound (hc.pow 2).aestronglyMeasurable (‖w‖^2) (Eventually.of_forall
      fun v => (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (hn v) _))⟩

private theorem eq_mean (hd : Module.finrank ℝ E = m) (hm : 3 ≤ m)
    (u : Directions E) (w : E) :
    (∫ v, ⟪equator b u v,w⟫_ℝ ∂uniform) = 0 := by
  have h := coord_integral_neg ((m:ℝ)-1) (f := fun y => y) measurable_id
  rw [integral_neg] at h
  rw [equator_integral b hd hm u w (fun s => s) measurable_id, integral_const_mul,
    show (∫ y, y ∂coordLaw ((m:ℝ)-1)) = 0 by linarith, mul_zero]

private theorem eq_square (hd : Module.finrank ℝ E = m) (hm : 3 ≤ m)
    (u : Directions E) (w : E) :
    (∫ v, ⟪equator b u v,w⟫_ℝ^2 ∂uniform) =
      (‖w‖^2 - ⟪(u:E),w⟫_ℝ^2) * (1 / ((m:ℝ)-1)) := by
  have hdim : 2 ≤ (m:ℝ)-1 := by
    have : (3:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hsq : ⟪(u:E),w⟫_ℝ^2 ≤ ‖w‖^2 := by
    have hi := abs_real_inner_le_norm (u:E) w
    rw [u.property,one_mul] at hi
    exact sq_le_sq.mpr (hi.trans_eq (abs_of_nonneg (norm_nonneg _)).symm)
  rw [equator_integral b hd hm u w (fun s => s^2) (by fun_prop)]
  simp only [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hsq)]
  rw [integral_const_mul,coord_second hdim]

private theorem eq_cross (hd : Module.finrank ℝ E = m) (hm : 3 ≤ m)
    (u : Directions E) (x w : E) :
    (∫ v, ⟪equator b u v,x⟫_ℝ * ⟪equator b u v,w⟫_ℝ ∂uniform) =
      (1 / ((m:ℝ)-1)) * ⟪x,w - ⟪(u:E),w⟫_ℝ • (u:E)⟫_ℝ := by
  have he (v) : ⟪equator b u v,x⟫_ℝ * ⟪equator b u v,w⟫_ℝ =
      (1/4) * (⟪equator b u v,x+w⟫_ℝ^2 - ⟪equator b u v,x-w⟫_ℝ^2) := by
    rw [inner_add_right,inner_sub_right]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_sub (eq_integrable b u (x+w)).2 (eq_integrable b u (x-w)).2,
    eq_square b hd hm, eq_square b hd hm, norm_add_sq_real, norm_sub_sq_real,
    inner_add_right, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_comm x (u:E)]
  ring

theorem latitude_first (hd : Module.finrank ℝ E = m) (hm : 3 ≤ m)
    (c : ℝ) (u : Directions E) (w : E) :
    (∫ v, ⟪lat b c (u,v),w⟫_ℝ ∂uniform) = c * ⟪(u:E),w⟫_ℝ := by
  simp only [lat,latitudeMix,inner_add_left,real_inner_smul_left]
  rw [integral_add (integrable_const _) ((eq_integrable b u w).1.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,eq_mean b hd hm,mul_zero,add_zero]

theorem latitude_cross (hd : Module.finrank ℝ E = m) (hm : 3 ≤ m)
    {c : ℝ} (hc : c^2 ≤ 1) (u : Directions E) (x w : E) :
    (∫ v, ⟪x,lat b c (u,v) - c • (u:E)⟫_ℝ * ⟪lat b c (u,v),w⟫_ℝ ∂uniform) =
      (1-c^2) / ((m:ℝ)-1) * ⟪x,w - ⟪(u:E),w⟫_ℝ • (u:E)⟫_ℝ := by
  let s := Real.sqrt (1-c^2)
  have he (v) : ⟪x,lat b c (u,v) - c • (u:E)⟫_ℝ * ⟪lat b c (u,v),w⟫_ℝ =
      (s*c*⟪(u:E),w⟫_ℝ) * ⟪equator b u v,x⟫_ℝ +
        (1-c^2) * (⟪equator b u v,x⟫_ℝ * ⟪equator b u v,w⟫_ℝ) := by
    rw [real_inner_comm _ x,lat,latitudeMix,add_sub_cancel_left,real_inner_smul_left,
      inner_add_left,real_inner_smul_left,real_inner_smul_left]
    dsimp only [s]
    linear_combination ⟪equator b u v,x⟫_ℝ * ⟪equator b u v,w⟫_ℝ * Real.sq_sqrt (sub_nonneg.mpr hc)
  have hi : Integrable (fun v => ⟪equator b u v,x⟫_ℝ * ⟪equator b u v,w⟫_ℝ) uniform := by
    refine (eq_integrable b u x).1.mul_bdd (eq_integrable b u w).1.aestronglyMeasurable
      (c := ‖w‖) (Eventually.of_forall fun v => ?_)
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans_eq (by rw [equator_unit,one_mul])
  simp_rw [he]
  rw [integral_add ((eq_integrable b u x).1.const_mul _) (hi.const_mul _),integral_const_mul,
    integral_const_mul,eq_mean b hd hm,eq_cross b hd hm]
  ring

end
end BorsukParity.SphereLaw
