module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The weighted argument at a balanced pole in §14. The cap area is
written as a tail integral in the cotangent coordinate. The normalizing
constant K is 2 / B((d-1)/2, 1/2) in the spherical application. -/

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace BorsukParity

noncomputable def balancedCap (d K x : ℝ) : ℝ :=
  ∫ y in Ioi x, K * (1 + y ^ 2) ^ (-d / 2)

noncomputable def balancedG (d K x : ℝ) : ℝ :=
  balancedCap d K x * Real.sqrt (1 + x ^ 2)

section Calculus

variable {d K : ℝ}

theorem balancedCap_nonneg (hK : 0 ≤ K) (x : ℝ) : 0 ≤ balancedCap d K x :=
  integral_nonneg fun _ => mul_nonneg hK (Real.rpow_nonneg (by positivity) _)

theorem balancedCap_deriv (hd : 2 ≤ d) (K x : ℝ) :
    HasDerivAt (balancedCap d K) (-(K * (1 + x ^ 2) ^ (-d / 2))) x := by
  let f (y : ℝ) := K * (1 + y ^ 2) ^ (-d / 2)
  have hi : Integrable f := by
    have h : (Module.finrank ℝ ℝ : ℝ) < d := by
      rw [Module.finrank_self, Nat.cast_one]
      linarith
    simpa only [f, Real.norm_eq_abs, sq_abs] using
      (integrable_rpow_neg_one_add_norm_sq (μ := volume) h).const_mul K
  have hc : Continuous f := continuous_const.mul
    ((continuous_const.add (continuous_id'.pow 2)).rpow_const (fun y => Or.inl (by change (1 + y ^ 2 : ℝ) ≠ 0; positivity)))
  have he : balancedCap d K = fun b => balancedCap d K 0 - ∫ y in (0 : ℝ)..b, f y := by
    ext b
    exact eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi
      hi.integrableOn hi.integrableOn)
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub _

private noncomputable def scale (x : ℝ) := Real.sqrt (1 + x ^ 2)
private noncomputable def density (d K x : ℝ) := K * (1 + x ^ 2) ^ (-d / 2)
private noncomputable def gSlope (d K x : ℝ) :=
  balancedCap d K x * (x / scale x) - density d K x * scale x

private theorem scale_pos (x : ℝ) : 0 < scale x :=
  Real.sqrt_pos.mpr (by positivity)

private theorem scale_sq (x : ℝ) : scale x ^ 2 = 1 + x ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem quadratic_deriv (x : ℝ) :
    HasDerivAt (fun y => 1 + y ^ 2) (2*x) x := by
  simpa using ((hasDerivAt_id' x).pow 2).const_add 1

private theorem scale_deriv (x : ℝ) : HasDerivAt scale (x / scale x) x := by
  convert! (quadratic_deriv x).sqrt (by positivity) using 1
  unfold scale
  ring

private theorem density_deriv (d K x : ℝ) :
    HasDerivAt (density d K) (-(d*x*density d K x) / scale x ^ 2) x := by
  convert! ((quadratic_deriv x).rpow_const (p := -d/2) (Or.inl (by positivity))).const_mul K using 1
  rw [scale_sq, Real.rpow_sub_one (by positivity : 1 + x ^ 2 ≠ 0)]
  unfold density
  ring

private theorem scale_deriv₂ (x : ℝ) :
    HasDerivAt (fun y => y / scale y) (1 / scale x ^ 3) x := by
  have hp := scale_pos x
  convert! (hasDerivAt_id' x).fun_div (scale_deriv x) hp.ne' using 1
  field_simp
  linarith only [scale_sq x]

private theorem balancedG_deriv (hd : 2 ≤ d) (K x : ℝ) :
    HasDerivAt (balancedG d K) (gSlope d K x) x := by
  convert! (balancedCap_deriv hd K x).mul (scale_deriv x) using 1
  unfold gSlope density
  ring

private theorem gSlope_deriv (hd : 2 ≤ d) (K x : ℝ) :
    HasDerivAt (gSlope d K)
      (balancedCap d K x / scale x ^ 3 + (d-2)*x*density d K x / scale x) x := by
  have hp := scale_pos x
  have hf : HasDerivAt (balancedCap d K) (-density d K x) x := balancedCap_deriv hd K x
  convert! (hf.mul (scale_deriv₂ x)).sub ((density_deriv d K x).mul (scale_deriv x)) using 1
  field_simp
  ring

theorem balancedG_convex (hd : 2 ≤ d) (hK : 0 ≤ K) : ConvexOn ℝ (Ici 0) (balancedG d K) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _) ?_
    (fun x _ => (balancedG_deriv hd K x).hasDerivWithinAt)
    (fun x _ => (gSlope_deriv hd K x).hasDerivWithinAt) ?_
  · exact fun x _ => (balancedG_deriv hd K x).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    have hp := scale_pos x
    have hf : 0 ≤ balancedCap d K x := balancedCap_nonneg hK x
    have hρ : 0 ≤ density d K x := by unfold density; positivity
    have hd' : 0 ≤ d-2 := by linarith
    positivity

private theorem balancedG_tangent (hd : 2 ≤ d) (hK : 0 ≤ K) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    balancedG d K x + gSlope d K x * (y-x) ≤ balancedG d K y := by
  have hc := balancedG_convex hd hK
  have h := balancedG_deriv hd K x
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have hs := hc.le_slope_of_hasDerivAt hx hy hxy h
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hs
    linarith only [hs]
  · simp [hxy]
  · have hs := hc.slope_le_of_hasDerivAt hy hx hxy h
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxy)] at hs
    linarith only [hs]

/-- A positive tangent slope contradicts the vanishing of the cap
integral, since √(1+y²) ≤ y+1 for positive y. -/
private theorem gSlope_nonpos (hd : 2 ≤ d) (hK : 0 ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    gSlope d K x ≤ 0 := by
  by_contra! hp
  have ht : Tendsto (balancedCap d K) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (f := fun y : ℝ => K * (1 + y ^ 2) ^ (-d / 2))
      (μ := volume) tendsto_id
  obtain ⟨y, hy, hf⟩ := ((eventually_gt_atTop (2*x+1)).and
    (ht.eventually (gt_mem_nhds (half_pos hp)))).exists
  have hy' : 0 ≤ y := by linarith only [hx, hy]
  have hs : Real.sqrt (1+y^2) ≤ y+1 := by
    rw [Real.sqrt_le_left (by linarith)]
    linarith
  have hg := balancedG_tangent hd hK hx hy'
  have hb : balancedG d K y ≤ (gSlope d K x / 2) * (y+1) :=
    mul_le_mul hf.le hs (Real.sqrt_nonneg _) (half_pos hp).le
  have hx' : 0 ≤ balancedG d K x := mul_nonneg (balancedCap_nonneg hK _) (Real.sqrt_nonneg _)
  linarith only [hg, hb, hx', mul_lt_mul_of_pos_left hy hp]

theorem balancedG_antitone (hd : 2 ≤ d) (hK : 0 ≤ K) :
    AntitoneOn (balancedG d K) (Ici 0) := by
  intro x hx y hy hxy
  exact (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
    (gSlope_nonpos hd hK hy) (sub_nonpos.mpr hxy))).trans (balancedG_tangent hd hK hy hx)

end Calculus

/-- Orthogonal components of one unit contact give the pointwise weight
bound. Here w is the pole height and h is the projected support. -/
theorem balanced_weight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u p a : E} (hu : ‖u‖ = 1) (hp : ‖p‖ = 1) (ha : ‖a‖ = 1)
    (horth : ⟪p, u⟫_ℝ = 0) {w h : ℝ} (hw : ⟪p, a⟫_ℝ = w) (hh : ⟪u, a⟫_ℝ = w*h) :
    w * Real.sqrt (1+h^2) ≤ 1 := by
  have hn : ‖p + h • u‖ = Real.sqrt (1+h^2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, real_inner_smul_right,
      horth, hp, norm_smul, hu, Real.norm_eq_abs]
    simp
  have hl := real_inner_le_norm (p + h • u) a
  rw [inner_add_left, hw, real_inner_smul_left, hh, hn, ha, mul_one] at hl
  apply (mul_le_mul_iff_of_pos_right (scale_pos h)).mp
  change w * scale h * scale h ≤ _
  rw [mul_assoc, ← sq, scale_sq, one_mul]
  unfold scale
  linarith only [hl]

/-- The spectral estimate for the unscaled contacts bounds the weighted
mean support. The spectral linear term is the square of M = E[w h]. -/
theorem balanced_mean {c t z M : ℝ} (ht : 0 < t+c) (hz : 0 < z)
    (hspec : c ≤ z^2 + c*(1-z^2) - (t+c)*M^2) :
    M / z ≤ Real.sqrt ((1-c)/(t+c)) := by
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hz) ht]
  linarith only [hspec]

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {h w : Ω → ℝ} {d K κ : ℝ}

/-- Weighted Jensen at κ. Integrate a supporting line directly. This only
requires integrability of the two moments and the unweighted cap area. -/
theorem balanced_jensen (hd : 2 ≤ d) (hK : 0 ≤ K) (hk : 0 ≤ κ)
    (hh : ∀ u, 0 ≤ h u) (hw : ∀ u, 0 ≤ w u)
    (hp : ∀ u, w u * Real.sqrt (1+(h u)^2) ≤ 1)
    (iw : Integrable w μ) (im : Integrable (fun u => w u * h u) μ)
    (ifc : Integrable (fun u => balancedCap d K (h u)) μ)
    (hmean : (∫ u, w u * h u ∂μ) ≤ κ * ∫ u, w u ∂μ) :
    balancedG d K κ * (∫ u, w u ∂μ) ≤ ∫ u, balancedCap d K (h u) ∂μ := by
  let a := gSlope d K κ
  have hpt (u : Ω) : (balancedG d K κ - a*κ)*w u + a*(w u*h u) ≤ balancedCap d K (h u) := by
    calc
      _ = w u * (balancedG d K κ + a*(h u-κ)) := by ring
      _ ≤ w u * balancedG d K (h u) :=
        mul_le_mul_of_nonneg_left (balancedG_tangent hd hK hk (hh u)) (hw u)
      _ = (w u * Real.sqrt (1+(h u)^2)) * balancedCap d K (h u) := by unfold balancedG; ring
      _ ≤ _ := mul_le_of_le_one_left (balancedCap_nonneg hK _) (hp u)
  have hi := integral_mono ((iw.const_mul (balancedG d K κ - a*κ)).fun_add (im.const_mul a)) ifc hpt
  rw [integral_add (iw.const_mul _) (im.const_mul _), integral_const_mul,
    integral_const_mul] at hi
  have ha : a ≤ 0 := gSlope_nonpos hd hK hk
  linarith only [hi, mul_le_mul_of_nonpos_left hmean ha]

/-- The balanced-pole area inequality from the spectral and spherical
integration formulas. With the normalizing constant above, the final
cap factor is I_s((d-1)/2,1/2), where s = (t+c)/(1+t). -/
theorem balanced_polar_bound {q z c t area : ℝ} (hd : 2 ≤ d) (hK : 0 ≤ K)
    (hc : c ≤ 1) (ht : 0 < t+c) (hq : 0 < q) (hz : q ≤ z)
    (hh : ∀ u, 0 ≤ h u) (hw : ∀ u, 0 ≤ w u)
    (hp : ∀ u, w u * Real.sqrt (1+(h u)^2) ≤ 1)
    (iw : Integrable w μ) (im : Integrable (fun u => w u * h u) μ)
    (ifc : Integrable (fun u => balancedCap d K (h u)) μ)
    (hwz : (∫ u, w u ∂μ) = z)
    (hspec : c ≤ z^2 + c*(1-z^2) - (t+c)*(∫ u, w u * h u ∂μ)^2)
    (harea : area = (∫ u, balancedCap d K (h u) ∂μ) / 2) :
    q / (2 * Real.sqrt ((t+c)/(1+t))) * balancedCap d K (Real.sqrt ((1-c)/(t+c))) ≤ area := by
  let k := Real.sqrt ((1-c)/(t+c))
  have hm : (∫ u, w u * h u ∂μ) ≤ k * ∫ u, w u ∂μ := by
    rw [hwz, ← div_le_iff₀ (hq.trans_le hz)]
    exact balanced_mean ht (hq.trans_le hz) hspec
  have hj := balanced_jensen hd hK (Real.sqrt_nonneg _) hh hw hp iw im ifc hm
  rw [hwz] at hj
  have hg : 0 ≤ balancedG d K k :=
    mul_nonneg (balancedCap_nonneg hK _) (Real.sqrt_nonneg _)
  have hs : (t+c)/(1+t) = 1 / (1+k^2) := by
    have h1 : 0 < 1+t := by linarith only [hc, ht]
    have h2 : 0 < 1+k^2 := by positivity
    rw [div_eq_div_iff h1.ne' h2.ne', mul_add, mul_one,
      show k^2 = (1-c)/(t+c) from Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hc) ht.le),
      mul_div_cancel₀ _ ht.ne']
    ring
  rw [harea, hs, one_div, Real.sqrt_inv, ← div_div, div_inv_eq_mul]
  change q / 2 * Real.sqrt (1+k^2) * balancedCap d K k ≤ _
  have hl := (mul_le_mul_of_nonneg_left hz hg).trans hj
  unfold balancedG at hl
  change balancedCap d K k * Real.sqrt (1+k^2) * q ≤ _ at hl
  linarith only [hl]

end Expectation

section Spectrum

variable {m c t : ℝ}

/-- Second, third, and higher degree estimates after inserting the
latitude second moment 1/(m-1). -/
theorem balanced_constants (hm : 13 ≤ m) (hc : 9/20 ≤ c) (hc' : c ≤ 1/2)
    (ht : 0 ≤ t) (hsq : t^2 = c + (1-c)/m) :
    t^2 ≤ 7/13 ∧ t^2 - (1-t^2)*(1/(m-1)) = c ∧
      -t^3 + (3*t*(1-t^2))*(1/(m-1)) < 0 ∧ t^4 + (1-t^4)*(1/(m-1)) < c := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m-1 := by linarith
  have hf := (eq_div_iff hm0.ne').mp (sub_eq_iff_eq_add'.mpr hsq)
  have hlo : 9/20 ≤ t^2 := by
    rw [hsq]
    exact hc.trans (le_add_of_nonneg_right (div_nonneg (by linarith) hm0.le))
  have hhi : t^2 ≤ 7/13 := by
    apply (mul_le_mul_iff_of_pos_right hm0).mp
    linarith only [hm, hf, mul_le_mul_of_nonneg_right hc' hm1.le]
  refine ⟨hhi, ?_, ?_, ?_⟩
  · field_simp
    linarith only [hf]
  · have ht' : 0 < t := by nlinarith only [ht, hlo]
    have hn : 0 < (m+2)*t^2 - 3 := by
      linarith only [hm, mul_le_mul_of_nonneg_left hlo (by linarith : 0 ≤ m+2)]
    field_simp
    linarith only [mul_pos ht' hn]
  · have hp : t^4 ≤ (7/13 : ℝ)^2 := by
      rw [show t^4 = (t^2)^2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) hhi _
    have hdiv : 1/(m-1) ≤ 1/12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith only [hc, hp, hdiv, mul_nonneg (by positivity : 0 ≤ t^4) (one_div_pos.mpr hm1).le]

noncomputable def balancedEigenBase (t y : ℝ) : ℂ :=
  ((-t : ℝ) : ℂ) + ((Real.sqrt (1-t^2) * y : ℝ) : ℂ) * Complex.I

private theorem balancedEigenBase_bound (ht : t^2 ≤ 1) {y : ℝ} (hy : y^2 ≤ 1) {j : ℕ} (hj : 4 ≤ j) :
    ‖balancedEigenBase t y ^ j‖ ≤ t^4 + (1-t^4)*y^2 := by
  have hsq : ‖balancedEigenBase t y‖^2 = t^2 + (1-t^2)*y^2 := by
    rw [balancedEigenBase, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity),
      neg_sq, mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht)]
  have hn : ‖balancedEigenBase t y‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [hsq]
    linarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht)]
  rw [norm_pow]
  apply (pow_le_pow_of_le_one (norm_nonneg _) hn hj).trans
  rw [show ‖balancedEigenBase t y‖^4 = (‖balancedEigenBase t y‖^2)^2 by ring, hsq]
  linarith only [mul_nonneg (sq_nonneg ((1-t^2)*y)) (sub_nonneg.mpr hy)]

/-- The higher degree eigenvalue bound, given the integral representation.
Only the support and second moment of the latitude coordinate are used. -/
theorem balanced_eigenvalue {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {j : ℕ}
    (hm : 13 ≤ m) (hc : 9/20 ≤ c) (hc' : c ≤ 1/2) (ht : 0 ≤ t)
    (hsq : t^2 = c + (1-c)/m) (hy : ∀ u, Y u ^ 2 ≤ 1)
    (iy : Integrable (fun u => Y u ^ 2) μ) (hy₂ : (∫ u, Y u ^ 2 ∂μ) = 1/(m-1))
    (hj : 2 ≤ j) : (∫ u, (balancedEigenBase t (Y u) ^ j).re ∂μ) ≤ c := by
  obtain ⟨ht', h₂, h₃, h₄⟩ := balanced_constants hm hc hc' ht hsq
  have ht1 : t^2 ≤ 1 := by linarith only [ht']
  have hs := Real.sq_sqrt (sub_nonneg.mpr ht1)
  rw [sq t] at hs
  rcases (show j = 2 ∨ j = 3 ∨ 4 ≤ j by omega) with rfl | rfl | hj'
  · have h (u) : (balancedEigenBase t (Y u) ^ 2).re = t^2 - (1-t^2)*(Y u)^2 := by
      simp [balancedEigenBase, sq, Complex.mul_re]
      linarith only [congrArg (fun x => x * (Y u)^2) hs]
    simp_rw [h]
    rw [integral_sub (integrable_const _) (iy.const_mul _), integral_const_mul,
      integral_const, probReal_univ, one_smul, hy₂, h₂]
  · have h (u) : (balancedEigenBase t (Y u) ^ 3).re =
        -t^3 + (3*t*(1-t^2))*(Y u)^2 := by
      simp [balancedEigenBase, pow_succ, Complex.mul_re, Complex.mul_im]
      linarith only [congrArg (fun x => x * t * (Y u)^2) hs]
    simp_rw [h]
    rw [integral_add (integrable_const _) (iy.const_mul _), integral_const_mul,
      integral_const, probReal_univ, one_smul, hy₂]
    exact h₃.le.trans (by linarith only [hc])
  · have hi := (integrable_const (μ := μ) (t^4)).fun_add (iy.const_mul (1-t^4))
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun u =>
      (Real.norm_eq_abs _).trans_le ((Complex.abs_re_le_norm _).trans
        (balancedEigenBase_bound ht1 (hy u) hj')))).trans ?_
    rw [integral_add (integrable_const _) (iy.const_mul _), integral_const_mul,
      integral_const, probReal_univ, one_smul, hy₂]
    exact h₄.le

/-- Sum the orthogonal degrees of the contact field. The input aⱼ is
the squared norm of the j-th component, and M² bounds a₁ from below by
projection onto the unit linear field. -/
theorem balanced_spectral_sum {a η : ℕ → ℝ} {z M R : ℝ}
    (ht : 0 ≤ t+c) (ha : ∀ j, 0 ≤ a j) (ha₀ : a 0 = z^2) (ha₁ : M^2 ≤ a 1)
    (hn : HasSum a 1) (hη₀ : η 0 = 1) (hη₁ : η 1 = -t)
    (hη : ∀ j, 2 ≤ j → η j ≤ c) (hsum : HasSum (fun j => η j * a j) R) (hR : c ≤ R) :
    c ≤ z^2 + c*(1-z^2) - (t+c)*M^2 := by
  have hb := ((hn.mul_left c).add (hasSum_ite_eq (0 : ℕ) ((1-c)*z^2))).sub
    (hasSum_ite_eq (1 : ℕ) ((t+c)*M^2))
  have h : R ≤ c*1 + (1-c)*z^2 - (t+c)*M^2 := by
    refine hasSum_le (fun j => ?_) hsum hb
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj
    · simp [hη₀, ha₀]
      linarith
    · simp [hη₁]
      linarith only [mul_le_mul_of_nonneg_left ha₁ ht]
    · simp only [ite_eq_right (show j ≠ 0 by omega), ite_eq_right (show j ≠ 1 by omega),
        add_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right (hη j hj) (ha j)
  linarith only [h, hR]

end Spectrum

end BorsukParity
