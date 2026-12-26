module

public import BorsukParity.LatitudeSpectrum

@[expose] public section

/-! Moments of a linear form on a latitude. Reflection kills the odd
powers of the transverse coordinate. Each remaining factor
`(R - x²)^l` has leading coefficient `(-1)^l`, exactly the real part of
the corresponding power of the imaginary unit. -/

open MeasureTheory Set Filter

namespace BorsukParity

open SphereLaw

variable {m t : ℝ}

/-- Reflection of a spherical coordinate preserves all real integrals. -/
theorem coord_integral_neg (d : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ y, f (-y) ∂coordLaw d) = ∫ y, f y ∂coordLaw d := by
  have hf' : Measurable (fun y => f (-y)) := hf.comp measurable_neg
  rw [coordLaw,integral_map measurable_cosine.aemeasurable hf'.aestronglyMeasurable,
    integral_map measurable_cosine.aemeasurable hf.aestronglyMeasurable,
    cotangentLaw,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  conv_rhs => rw [← integral_neg_eq_self]
  simp only [cosine,neg_sq,neg_div]

private theorem coord_integrable_continuous {d : ℝ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f (coordLaw d) := by
  have := coord_probability hd
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).image hf).isBounded.exists_norm_le
  apply Integrable.of_bound hf.aestronglyMeasurable C
  filter_upwards [coord_ae d] with y hy
  exact hC _ (mem_image_of_mem _ (show y ∈ Icc (-1:ℝ) 1 by constructor <;> nlinarith))

/-- A common factor for the two binomial sums. -/
private noncomputable def latitudeWeight (t : ℝ) (j k : ℕ) (y : ℝ) :=
  (Real.sqrt (1-t^2)*y)^k * (-t)^(j-k) * (j.choose k : ℝ)

/-- The k-th factor after averaging over the two signs. -/
private noncomputable def pairedPower (j k : ℕ) (R x : ℝ) :=
  ((Real.sqrt (R-x^2)^k + (-Real.sqrt (R-x^2))^k)/2)*x^(j-k)

private theorem real_binomial (j : ℕ) (t R x y : ℝ) :
    ((-t*x + Real.sqrt (1-t^2)*Real.sqrt (R-x^2)*y)^j +
      (-t*x + Real.sqrt (1-t^2)*Real.sqrt (R-x^2)*(-y))^j)/2 =
    ∑ k ∈ Finset.range (j+1), latitudeWeight t j k y * pairedPower j k R x := by
  let u := Real.sqrt (R-x^2)
  let v := Real.sqrt (1-t^2)
  change ((-t*x+v*u*y)^j+(-t*x+v*u*(-y))^j)/2 = _
  rw [show -t*x+v*u*y = u*(v*y)+(-t)*x by ring,
    show -t*x+v*u*(-y) = (-u)*(v*y)+(-t)*x by ring,
    add_pow,add_pow,← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  unfold latitudeWeight pairedPower u v
  simp only [mul_pow]
  ring

private theorem complex_binomial (j : ℕ) (t y : ℝ) :
    (balancedEigenBase t y ^ j).re =
    ∑ k ∈ Finset.range (j+1), latitudeWeight t j k y * (Complex.I ^ k).re := by
  rw [balancedEigenBase, add_comm, add_pow, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow]
  simp only [← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,latitudeWeight]
  ring

private theorem even_binomial (R : ℝ) {l j : ℕ} (hl : 2*l ≤ j) :
    ∃ c : ℕ → ℝ, ∀ x : ℝ, (R-x^2)^l*x^(j-2*l) = (-1:ℝ)^l*x^j +
      ∑ i ∈ Finset.range j, c i*x^i := by
  let d (r : ℕ) := (-1:ℝ)^r * R^(l-r) * (l.choose r:ℝ)
  let e (r : ℕ) := 2*r+(j-2*l)
  refine ⟨fun i => ∑ r ∈ Finset.range l, if e r = i then d r else 0, ?_⟩
  intro x
  have he (r : ℕ) : (-x^2)^r * R^(l-r) * (l.choose r:ℝ) * x^(j-2*l) =
      d r*x^e r := by
    unfold d e
    rw [pow_add, pow_mul, show -(x^2) = (-1:ℝ)*x^2 by ring, mul_pow]
    ring
  rw [show R-x^2 = -x^2+R by ring, add_pow, Finset.sum_mul]
  simp_rw [he]
  rw [Finset.sum_range_succ,add_comm]
  apply congrArg₂ (· + ·)
  · rw [show e l = j by unfold e; omega]
    simp [d]
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    have her : e r < j := by
      rw [Finset.mem_range] at hr
      unfold e
      omega
    simp [ite_mul,her]

private theorem paired_power_coeffs (R : ℝ) (j k : ℕ) :
    ∃ c : ℕ → ℝ, k ≤ j → ∀ x : ℝ, x^2 ≤ R →
      pairedPower j k R x = (Complex.I^k).re * x^j + ∑ i ∈ Finset.range j, c i*x^i := by
  by_cases hk : k ≤ j
  · have hi (l : ℕ) : Complex.I^(2*l) = ((-1:ℝ)^l : ℝ) := by
      rw [pow_mul,Complex.I_sq]
      simp
    rcases Nat.even_or_odd k with ⟨l,hl⟩ | ⟨l,hl⟩
    · obtain ⟨c,hc⟩ := even_binomial R (l := l) (j := j) (by omega)
      refine ⟨c,fun _ x hx => ?_⟩
      rw [show k = 2*l by omega,hi,Complex.ofReal_re,← hc,pairedPower,
        pow_mul,pow_mul,neg_sq,Real.sq_sqrt (sub_nonneg.mpr hx)]
      ring
    · refine ⟨fun _ => 0,fun _ x _ => ?_⟩
      rw [show k = 2*l+1 by omega,pow_succ,hi,pairedPower]
      simp only [pow_succ,pow_mul,Complex.mul_re,Complex.I_re,Complex.I_im,
        Complex.ofReal_im,Complex.ofReal_re,zero_mul,Finset.sum_const_zero]
      ring
  · exact ⟨fun _ => 0,fun h => (hk h).elim⟩

private theorem weight_integral {d : ℝ} (hd : 2 ≤ d) (j : ℕ) (t : ℝ) (c : ℕ → ℝ) :
    (∫ y, ∑ k ∈ Finset.range (j+1), latitudeWeight t j k y * c k ∂coordLaw d) =
      ∑ k ∈ Finset.range (j+1), (∫ y, latitudeWeight t j k y ∂coordLaw d) * c k := by
  rw [integral_finsetSum _ fun k _ => coord_integrable_continuous hd
    (by unfold latitudeWeight; fun_prop)]
  simp_rw [integral_mul_const]

private theorem moment_terms {d : ℝ} (hd : 2 ≤ d) (j : ℕ) (t R x : ℝ) :
    (∫ y, (-t*x + Real.sqrt (1-t^2)*Real.sqrt (R-x^2)*y)^j ∂coordLaw d) =
      ∑ k ∈ Finset.range (j+1), (∫ y, latitudeWeight t j k y ∂coordLaw d) *
        pairedPower j k R x := by
  let f (y : ℝ) := (-t*x + Real.sqrt (1-t^2)*Real.sqrt (R-x^2)*y)^j
  have hf : Continuous f := by unfold f; fun_prop
  have hi := coord_integrable_continuous hd hf
  have hi' := coord_integrable_continuous hd (hf.comp continuous_neg)
  calc
    _ = ∫ y, (f y + f (-y))/2 ∂coordLaw d := by
      change (∫ y, f y ∂coordLaw d) = _
      rw [integral_div,integral_add hi (show Integrable (fun y => f (-y)) _ from hi'),
        coord_integral_neg _ hf.measurable]
      ring
    _ = _ := by
      unfold f
      simp_rw [real_binomial]
      exact weight_integral hd _ _ _

private theorem eigen_terms (hm : 2 ≤ m-1) (j : ℕ) (t : ℝ) :
    latitudeEigen m t j =
      ∑ k ∈ Finset.range (j+1), (∫ y, latitudeWeight t j k y ∂coordLaw (m-1)) *
        (Complex.I ^ k).re := by
  unfold latitudeEigen
  simp_rw [complex_binomial]
  exact weight_integral hm _ _ _

/-- The conditional j-th moment is a polynomial of degree at most j
in x. Its top coefficient is the normalized zonal eigenvalue at −t.
The lower coefficients are independent of the starting direction. -/
theorem latitude_polynomial (hm : 13 ≤ m) (_ht : t ∈ Icc (-1:ℝ) 1) (j : ℕ) (R : ℝ) :
    ∃ c : ℕ → ℝ, ∀ x : ℝ, x^2 ≤ R →
      (∫ y, (-t*x + Real.sqrt (1-t^2)*Real.sqrt (R-x^2)*y)^j ∂coordLaw (m-1)) =
        latitudeEigen m t j * x^j + ∑ i ∈ Finset.range j, c i * x^i := by
  have hd : 2 ≤ m-1 := by linarith
  choose c hc using fun k => paired_power_coeffs R j k
  let w (k : ℕ) := ∫ y, latitudeWeight t j k y ∂coordLaw (m-1)
  refine ⟨fun i => ∑ k ∈ Finset.range (j+1), w k*c k i, ?_⟩
  intro x hx
  rw [moment_terms hd, eigen_terms hd]
  calc
    _ = ∑ k ∈ Finset.range (j+1), (w k * (Complex.I ^ k).re * x^j +
        ∑ i ∈ Finset.range j, w k*c k i*x^i) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hc k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) x hx,mul_add,Finset.mul_sum]
      unfold w
      simp only [mul_assoc]
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_comm]
      simp_rw [Finset.sum_mul]
      rfl

end BorsukParity
