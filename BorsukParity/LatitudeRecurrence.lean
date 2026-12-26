module

public import BorsukParity.LatitudePolynomial

@[expose] public section

/-! Integration by parts in the coordinate density gives the three-term
recurrence for latitude eigenvalues. We use the recurrence both for
estimates at a fixed angle and for the first variation at a pole. -/

open MeasureTheory Set Filter
open scoped Topology

namespace BorsukParity
open SphereLaw

variable {m t : ℝ}

theorem coordinate_parts {d : ℝ} (hd : 4 ≤ d) {g g' : ℝ → ℝ}
    (hg : ∀ y, HasDerivAt g (g' y) y) (hc : Continuous g') :
    (∫ y, ((1-y^2)*g' y - (d-1)*y*g y) ∂coordLaw d) = 0 := by
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt
  let k := (d-3)/2
  have hk : 0 < k := by unfold k; linarith
  let F (y : ℝ) := (1 / mass d * (1-y^2)^(k+1)) * g y
  let f (y : ℝ) := (1 / mass d * (1-y^2)^k) * ((1-y^2)*g' y - (d-1)*y*g y)
  have cf : Continuous f := by
    have : Continuous (fun y : ℝ => (1-y^2)^k) :=
      (continuous_const.sub (continuous_id'.pow 2)).rpow_const (fun _ => Or.inr hk.le)
    unfold f
    fun_prop
  have hder (y : ℝ) (hyi : y ∈ uIcc (-1:ℝ) 1) : HasDerivAt F (f y) y := by
    have hy : HasDerivAt (fun x : ℝ => 1-x^2) (-(2*y)) y := by
      simpa using ((hasDerivAt_id' y).pow 2).const_sub 1
    unfold F f
    convert! ((hy.rpow_const (p := k+1) (Or.inr (by linarith))).const_mul (1/mass d)).mul
      (hg y) using 1
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hyi
    rw [add_sub_cancel_right, Real.rpow_add_one' (by nlinarith [hyi.1,hyi.2] : 0 ≤ 1-y^2)
      (by linarith : k + 1 ≠ 0)]
    unfold k
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (cf.intervalIntegrable _ _)
  have hf : F 1 - F (-1) = 0 := by
    have hp : k+1 ≠ 0 := by linarith
    norm_num [F, Real.zero_rpow hp]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo,hf] at h
  rw [coord_continuous_integral (by linarith : 2 ≤ d) (by fun_prop)]
  exact h

private theorem base_deriv (t : ℝ) (j : ℕ) (y : ℝ) :
    HasDerivAt (fun x => (balancedEigenBase t x ^ (j+1)).im)
      (((j:ℝ)+1)*Real.sqrt (1-t^2)*(balancedEigenBase t y ^ j).re) y := by
  have ha : HasDerivAt (balancedEigenBase t) (↑(Real.sqrt (1-t^2))*Complex.I) y := by
    unfold balancedEigenBase
    simpa using ((((hasDerivAt_id' y).const_mul (Real.sqrt (1-t^2))).ofReal_comp).mul_const
      Complex.I).const_add ((-t:ℝ):ℂ)
  have hh := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (ha.fun_pow (j+1))
  convert! hh using 1
  simp [Complex.mul_im,Complex.mul_re]
  ring

private theorem recurrence_identity (m : ℝ) (ht : t^2 ≤ 1) (j : ℕ) (y : ℝ) :
    ((j:ℝ)+m-1)*(balancedEigenBase t y ^ (j+2)).re -
      (2*(j:ℝ)+m)*(-t)*(balancedEigenBase t y ^ (j+1)).re +
      ((j:ℝ)+1)*(balancedEigenBase t y ^ j).re =
    Real.sqrt (1-t^2) * ((1-y^2)*(((j:ℝ)+1)*Real.sqrt (1-t^2)*
      (balancedEigenBase t y ^ j).re) - (m-1-1)*y*(balancedEigenBase t y ^ (j+1)).im) := by
  rw [pow_succ _ (j+1),pow_succ _ j]
  simp only [Complex.mul_re,Complex.mul_im]
  generalize balancedEigenBase t y ^ j = z
  simp only [balancedEigenBase,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  linear_combination -((j:ℝ)+1) * z.re * Real.sq_sqrt (sub_nonneg.mpr ht)

theorem latitude_recurrence (hm : 13 ≤ m) (ht : t^2 ≤ 1) (j : ℕ) :
    ((j:ℝ)+m-1)*latitudeEigen m t (j+2) =
      (2*(j:ℝ)+m)*(-t)*latitudeEigen m t (j+1) - ((j:ℝ)+1)*latitudeEigen m t j := by
  have hb : Continuous (balancedEigenBase t) := by unfold balancedEigenBase; fun_prop
  have hi (k : ℕ) : Integrable (fun y => (balancedEigenBase t y ^ k).re) (coordLaw (m-1)) := by
    have := coord_probability (by linarith : 2 ≤ m-1)
    obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).image
      (show Continuous (fun y => (balancedEigenBase t y ^ k).re) by fun_prop)).isBounded.exists_norm_le
    apply Integrable.of_bound (by fun_prop) C
    filter_upwards [coord_ae (m-1)] with y hy
    exact hC _ (mem_image_of_mem _ (show y ∈ Icc (-1:ℝ) 1 by constructor <;> nlinarith))
  have he := coordinate_parts (by linarith : 4 ≤ m-1) (base_deriv t j) (by fun_prop)
  have he' := congrArg (fun r => Real.sqrt (1-t^2)*r) he
  change Real.sqrt (1-t^2) * _ = Real.sqrt (1-t^2) * 0 at he'
  rw [← integral_const_mul, mul_zero] at he'
  simp_rw [← recurrence_identity m ht j] at he'
  have hi' : Integrable (fun y => ((j:ℝ)+m-1)*(balancedEigenBase t y ^ (j+2)).re -
      (2*(j:ℝ)+m)*(-t)*(balancedEigenBase t y ^ (j+1)).re) (coordLaw (m-1)) :=
    ((hi (j+2)).const_mul ((j:ℝ)+m-1)).sub ((hi (j+1)).const_mul ((2*(j:ℝ)+m)*(-t)))
  rw [integral_add hi' ((hi _).const_mul _),
    integral_sub ((hi _).const_mul _) ((hi _).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at he'
  unfold latitudeEigen
  linarith only [he']

end BorsukParity
