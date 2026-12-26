module

public import BorsukParity.Retention

@[expose] public section

/-! The two support means of §14. A short fixed interval in the cap
integral handles small mean support without needing a concentration
estimate. For the upper bound on the mean we use a quadratic bound on
the covariance and the spectral estimate for unscaled contacts. -/

open MeasureTheory Set Filter
open scoped Topology

namespace BorsukParity

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {h w : Ω → ℝ} {d m : ℕ} {K c t z L : ℝ}

private theorem small_support_interval (hd : 2 ≤ d) (hK : 1/2 ≤ K)
    {x : ℝ} (hx : 0 ≤ x) :
    (0.000005 * (1.18466 ^ d)⁻¹) * (0.6351 - x) ≤ balancedCap d K x := by
  rcases le_total x 0.6351 with h | h
  · have h' := balancedCap_interval_lower
      (by exact_mod_cast (show 1 < d by omega) : 1 < (d:ℝ))
      (by linarith : 0 ≤ K) (by norm_num : (0:ℝ) ≤ 0.00001)
      (by norm_num : (0:ℝ) ≤ 0.6351) h
      (by norm_num : 1+((0.6351:ℝ)+0.00001)^2 ≤ 1.18466^2)
    rw [Real.rpow_neg (by positivity), Real.rpow_div_two_eq_sqrt _ (by positivity),
      Real.rpow_natCast, Real.sqrt_sq (by norm_num)] at h'
    apply le_trans _ h'
    exact (mul_le_of_le_one_right (by positivity) (by linarith : 0.6351-x ≤ 1)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)).trans
      (balancedCap_nonneg (by linarith) x)

/-- Uniform small-support branch, with no assumptions on the law of h
beyond nonnegativity, its mean and integrability. -/
theorem latitude_small_support :
    ∀ᶠ d : ℕ in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω)
      [IsProbabilityMeasure ν] (K : ℝ) (h : Ω → ℝ),
      1/2 ≤ K → (∀ x, 0 ≤ h x) → Integrable h ν →
      Integrable (fun x => balancedCap d K (h x)) ν →
      (∫ x, h x ∂ν) ≤ 0.635 →
      (1.18468 ^ d)⁻¹ ≤ ∫ x, balancedCap d K (h x) ∂ν := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1.18466 : ℝ) / 1.18468) (by norm_num)
  filter_upwards [eventually_ge_atTop 2, ht.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.0000000005))] with d hd hδ Ω _ ν _ K h hK hh hi hf hm
  have hl := integral_mono (((integrable_const (0.6351:ℝ)).sub hi).const_mul
    (0.000005 * (1.18466 ^ d)⁻¹)) hf (fun x => small_support_interval hd hK (hh x))
  simp only [Pi.sub_apply, integral_const_mul, integral_sub (integrable_const _) hi,
    integral_const, probReal_univ, one_smul] at hl
  rw [div_pow, div_eq_mul_inv] at hδ
  have hg := mul_le_mul_of_nonneg_left hδ.le (show 0 ≤ (1.18466 ^ d:ℝ)⁻¹ by positivity)
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hg
  linarith only [hg,hl,mul_le_mul_of_nonneg_left hm (show 0 ≤ (1.18466 ^ d:ℝ)⁻¹ by positivity)]

/-- The covariance with a height between zero and one costs less than
the slack in the upper endpoint of the mean-support range. -/
theorem latitude_mean (hc : 0.4999999 ≤ c) (ht : 0.7071067 ≤ t)
    (hz : 0.7 ≤ z) (hw : ∀ x, w x ∈ Icc (0:ℝ) 1)
    (iw : Integrable w ν) (hwm : (∫ x, w x ∂ν) = z)
    (iwh : Integrable (fun x => w x * h x) ν)
    {μ : ℝ}
    (ih : Integrable (fun x => (h x-μ)^2) ν)
    (hv : (∫ x, (h x - μ)^2 ∂ν) ≤ 1/10^14)
    (hspec : c ≤ z^2 + c*(1-z^2) - (t+c)*(∫ x, w x*h x ∂ν)^2) :
    μ ≤ 0.643595 := by
  have hz' : 0 < z := by linarith
  have hct : 0 < t+c := by linarith
  have hM := balanced_mean hct hz' hspec
  have htop : Real.sqrt ((1-c)/(t+c)) ≤ 0.6435945 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,(div_le_iff₀ hct).mpr (by linarith)⟩
  have hM' := (div_le_iff₀ hz').mp (hM.trans htop)
  have he (x : Ω) :
      μ * w x - w x * h x ≤ 0.0000001 + 2500000 * (h x - μ)^2 := by
    rcases le_total μ (h x) with h' | h'
    · linarith only [mul_le_mul_of_nonneg_left h' (hw x).1, sq_nonneg (h x-μ)]
    · linarith only [mul_le_mul_of_nonneg_right (hw x).2 (sub_nonneg.mpr h'),
        sq_nonneg (h x-μ+0.0000002)]
  have hu := integral_mono ((iw.const_mul μ).sub iwh)
    ((integrable_const (0.0000001:ℝ)).add (ih.const_mul 2500000)) he
  simp only [Pi.sub_apply,Pi.add_apply] at hu
  rw [integral_sub (iw.const_mul _) iwh, integral_add (integrable_const _) (ih.const_mul _),
    integral_const_mul, integral_const, integral_const_mul, probReal_univ, one_smul, hwm] at hu
  apply (mul_le_mul_iff_left₀ hz').mp
  linarith only [hz,hv,hu,hM']

/-- Antipodal symmetry and diameter at most 1+2r imply mean raw support
at most 1/2+r on any probability space of unit vectors. -/
theorem raw_mean_of_symmetry {g k : Ω → ℝ} {r : ℝ}
    (ig : Integrable g ν) (ik : Integrable k ν)
    (he : (∫ x, g x ∂ν) = ∫ x, k x ∂ν)
    (h : ∀ x, g x + k x ≤ 1+2*r) : (∫ x, g x ∂ν) ≤ 1/2+r := by
  have ht := integral_mono (ig.add ik) (integrable_const (1+2*r)) h
  simp only [Pi.add_apply] at ht
  rw [integral_add ig ik, integral_const, probReal_univ, one_smul, ← he] at ht
  linarith

end BorsukParity
