module

public import BorsukParity.Asymptotic
public import BorsukParity.Balanced
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

/-! Polar integration in §§11 and 14, using t = cot φ. We separate the
spherical sampling law from the computation of the probability of a
positive polar under that law. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace BorsukParity

variable {d K : ℝ}

/-- In dimension d the cotangent coordinate has density
K (1 + t²)^(-d/2) / 2, with K = 2/B((d-1)/2, 1/2). -/
noncomputable def cotangentLaw (d K : ℝ) : Measure ℝ :=
  volume.withDensity fun t => ENNReal.ofReal (K * (1 + t ^ 2) ^ (-d / 2) / 2)

theorem finite_cotangentLaw (hd : 1 < d) (hK : 0 ≤ K) :
    IsFiniteMeasure (cotangentLaw d K) := by
  have h : (Module.finrank ℝ ℝ : ℝ) < d := by simpa using hd
  have hi : Integrable (fun t : ℝ => K * (1 + t ^ 2) ^ (-d / 2) / 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      ((integrable_rpow_neg_one_add_norm_sq (μ := volume) h).const_mul K).div_const 2
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun t => by
    change (0 : ℝ) ≤ K * (1 + t ^ 2) ^ (-d / 2) / 2
    positivity)]
  exact ENNReal.ofReal_ne_top

private theorem cotangent_real (d : ℝ) (hK : 0 ≤ K) {S : Set ℝ} (hS : MeasurableSet S) :
    (cotangentLaw d K).real S = (∫ t in S, K * (1+t^2)^(-d/2)) / 2 := by
  unfold cotangentLaw
  rw [withDensity_real_apply_eq_integral _ _ hS.nullMeasurableSet, ← integral_div]
  · apply integral_congr_ae
    exact Eventually.of_forall fun _ => ENNReal.toReal_ofReal (by positivity)
  · exact (by fun_prop : Measurable (fun t : ℝ =>
      ENNReal.ofReal (K * (1+t^2)^(-d/2) / 2))).aemeasurable
  · exact Eventually.of_forall fun _ _ => ENNReal.ofReal_lt_top

theorem cotangent_tail (d : ℝ) (hK : 0 ≤ K) (x : ℝ) :
    (cotangentLaw d K).real (Ioi x) = balancedCap d K x / 2 :=
  cotangent_real d hK measurableSet_Ioi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit vectors orthogonal to p. -/
abbrev TangentDirections (p : Directions E) :=
  {u : E // ‖u‖ = 1 ∧ ⟪(p : E), u⟫_ℝ = 0}

private theorem meridian_norm (p : Directions E) (u : TangentDirections p) (t : ℝ) :
    ‖t • (p : E) - (u : E)‖ = Real.sqrt (1+t^2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity), norm_sub_sq_real, norm_smul, Real.norm_eq_abs, p.property,
    u.property.1, real_inner_smul_left, u.property.2, mul_one, sq_abs]
  ring

/-- The meridian through p and -u, parametrized by t = cot φ. -/
noncomputable def meridian (p : Directions E) (a : TangentDirections p × ℝ) : Directions E :=
  ⟨(Real.sqrt (1 + a.2^2))⁻¹ • (a.2 • (p : E) - (a.1 : E)), by
    have h : 0 < Real.sqrt (1 + a.2^2) := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h),
      meridian_norm, inv_mul_cancel₀ h.ne']⟩

theorem continuous_meridian (p : Directions E) : Continuous (meridian p) := by
  have hs : Continuous (fun a : TangentDirections p × ℝ => (Real.sqrt (1 + a.2^2))⁻¹) :=
    (continuous_const.add (continuous_snd.pow 2)).sqrt.inv₀ (fun a => by
      change Real.sqrt (1 + a.2^2) ≠ 0
      positivity)
  exact (hs.smul ((continuous_snd.smul continuous_const).sub
    (continuous_subtype_val.comp continuous_fst))).subtype_mk _

/-- The unscaled support of the central projection, equal to h in §14
and to h/q for the scaled contacts in §11. -/
noncomputable def polarSlope (A : Set E) (p : Directions E) (u : TangentDirections p) : ℝ :=
  sSup ((fun a => ⟪(u : E), a⟫_ℝ / ⟪(p : E), a⟫_ℝ) '' A)

variable {p : Directions E} {A : Set E}

/-- Strict inequality is exact for each meridian, since the maximum
defining the support is attained on every nonempty compact contact set. -/
theorem meridian_mem_polar_iff (hA : IsCompact A) (hne : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < ⟪(p : E), a⟫_ℝ) (u : TangentDirections p) (t : ℝ) :
    meridian p (u,t) ∈ positivePolar A ↔ polarSlope A p u < t := by
  let f (a : E) := ⟪(u : E), a⟫_ℝ / ⟪(p : E), a⟫_ℝ
  have hf : ContinuousOn f A := (continuous_const.inner continuous_id).continuousOn.div
    (continuous_const.inner continuous_id).continuousOn (fun a ha => (hpos a ha).ne')
  obtain ⟨b, hb, hmax⟩ := hA.exists_isMaxOn hne hf
  have hg : IsGreatest (f '' A) (f b) :=
    ⟨⟨b, hb, rfl⟩, by rintro _ ⟨a, ha, rfl⟩; exact hmax ha⟩
  have he (a) (ha : a ∈ A) :
      0 < ⟪(meridian p (u,t) : E), a⟫_ℝ ↔ f a < t := by
    have hs : 0 < (Real.sqrt (1+t^2))⁻¹ := by positivity
    change 0 < ⟪(Real.sqrt (1+t^2))⁻¹ • (t • (p : E) - (u : E)), a⟫_ℝ ↔ _
    unfold f
    rw [real_inner_smul_left, mul_pos_iff_of_pos_left hs, inner_sub_left,
      real_inner_smul_left, sub_pos, div_lt_iff₀ (hpos a ha)]
  change (∀ a ∈ A, _) ↔ sSup (f '' A) < t
  rw [hg.csSup_eq]
  exact ⟨fun h => (he b hb).mp (h b hb), fun h a ha => (he a ha).mpr ((hmax ha).trans_lt h)⟩

variable [MeasurableSpace E] [BorelSpace E]
  {ν : Measure (TangentDirections p)} [IsProbabilityMeasure ν]
  {μ : Measure (Directions E)}

/-- The spherical sampling hypothesis at p. A tangent direction and the
cotangent coordinate are independent, and their meridian image has law μ. -/
def HasCotangentLaw (μ : Measure (Directions E)) (p : Directions E)
    (ν : Measure (TangentDirections p)) (d K : ℝ) : Prop :=
  (ν.prod (cotangentLaw d K)).map (meridian p) = μ

omit [MeasurableSpace E] [BorelSpace E] in
private theorem polar_sections (d : ℝ) (hK : 0 ≤ K)
    (hA : IsCompact A) (hne : A.Nonempty) (hpos : ∀ a ∈ A, 0 < ⟪(p : E), a⟫_ℝ) :
    (fun u => (cotangentLaw d K).real (Prod.mk u ⁻¹' (meridian p ⁻¹' positivePolar A))) =
      fun u => balancedCap d K (polarSlope A p u) / 2 := by
  funext u
  have he : Prod.mk u ⁻¹' (meridian p ⁻¹' positivePolar A) = Ioi (polarSlope A p u) :=
    Set.ext fun t => meridian_mem_polar_iff hA hne hpos u t
  rw [he, cotangent_tail d hK]

/-- The integrability needed in the balanced-pole bound follows from the
finite measure of the joint event. -/
theorem integrable_polar_cap (hd : 1 < d) (hK : 0 ≤ K) (hA : IsCompact A)
    (hne : A.Nonempty) (hpos : ∀ a ∈ A, 0 < ⟪(p : E), a⟫_ℝ) :
    Integrable (fun u => balancedCap d K (polarSlope A p u)) ν := by
  have := finite_cotangentLaw hd hK
  have hs := (isOpen_positivePolar hA).measurableSet.preimage (continuous_meridian p).measurable
  have hi := Measure.integrable_measure_prodMk_left (μ := ν) (ν := cotangentLaw d K)
    hs (measure_ne_top _ _)
  rw [polar_sections d hK hA hne hpos] at hi
  simpa using hi.mul_const 2

omit [IsProbabilityMeasure ν] in
/-- Polar integration for arbitrary compact contacts of positive height.
The law of the spherical coordinates is the only distributional input. -/
theorem polar_integral (hd : 1 < d) (hK : 0 ≤ K) (hlaw : HasCotangentLaw μ p ν d K)
    (hA : IsCompact A) (hne : A.Nonempty) (hpos : ∀ a ∈ A, 0 < ⟪(p : E), a⟫_ℝ) :
    μ.real (positivePolar A) = (∫ u, balancedCap d K (polarSlope A p u) ∂ν) / 2 := by
  have := finite_cotangentLaw hd hK
  have hm := (continuous_meridian p).measurable
  have hs := (isOpen_positivePolar hA).measurableSet
  have he := hs.preimage hm
  rw [← hlaw, measureReal_def, Measure.map_apply hm hs, Measure.prod_apply he,
    ← integral_toReal (measurable_measure_prodMk_left he).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _)]
  change (∫ u, (cotangentLaw d K).real (Prod.mk u ⁻¹' (meridian p ⁻¹' positivePolar A)) ∂ν) = _
  rw [polar_sections d hK hA hne hpos, integral_div]

/-- The two tails have the same mass by reflection of the density. -/
theorem cotangent_two_tails (hd : 1 < d) (hK : 0 ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    (cotangentLaw d K).real {t | x < |t|} = balancedCap d K x := by
  have := finite_cotangentLaw hd hK
  have he : {t : ℝ | x < |t|} = Ioi x ∪ Iio (-x) := by
    ext t
    simp only [mem_ofPred_eq, lt_abs, mem_union, mem_Ioi, mem_Iio, lt_neg]
  have hdis : Disjoint (Ioi x) (Iio (-x)) := Set.disjoint_left.mpr fun _ ha hb =>
    (not_lt_of_ge (neg_le_self hx)) (ha.trans hb)
  rw [he, measureReal_union hdis measurableSet_Iio, cotangent_tail d hK,
    cotangent_real d hK measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
    ← integral_comp_neg_Ioi]
  simp only [neg_sq, balancedCap]
  ring

variable {c r : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- For an opposite pair of open caps with axis p the condition only
depends on the cotangent coordinate, through its absolute value. -/
theorem meridian_mem_capPair_iff (p : Directions E) (u : TangentDirections p) (t : ℝ)
    (hc : 0 < c) (hr : 0 < r) (h : c^2 + r^2 = 1) :
    meridian p (u,t) ∈ capPair c r (p : E) ↔ c/r < |t| := by
  have hs : 0 < Real.sqrt (1 + t^2) := by positivity
  have he : ⟪(p : E), (meridian p (u,t) : E)⟫_ℝ = t / Real.sqrt (1+t^2) := by
    change ⟪(p : E), (Real.sqrt (1+t^2))⁻¹ • (t • (p : E) - (u : E))⟫_ℝ = _
    rw [real_inner_smul_right, inner_sub_right, u.property.2, real_inner_smul_self_right,
      p.property, mul_one, mul_one, sub_zero, div_eq_inv_mul]
  rw [mem_capPair_iff p.property hc hr.le h, he, abs_div, abs_of_pos hs,
    ← sq_lt_sq₀ hc.le (div_nonneg (abs_nonneg _) hs.le),
    ← sq_lt_sq₀ (div_pos hc hr).le (abs_nonneg _), div_pow, div_pow, sq_abs,
    Real.sq_sqrt (by positivity), lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> intro ht <;> linarith only [ht, congrArg (fun z => z*t^2) h]

/-- Exact area of the opposite cap pair used in §8, expressed using the
same cap integral as in §14. -/
theorem capPair_integral (hd : 1 < d) (hK : 0 ≤ K) (hlaw : HasCotangentLaw μ p ν d K)
    (hc : 0 < c) (hr : 0 < r) (h : c^2 + r^2 = 1) :
    μ.real (capPair c r (p : E)) = balancedCap d K (c/r) := by
  have := finite_cotangentLaw hd hK
  have hs : IsOpen (capPair c r (p : E)) := by
    have he : Continuous (fun e : Directions E => c • (e : E)) := by fun_prop
    exact (isOpen_lt (continuous_const.dist he) continuous_const).union
      (isOpen_lt (continuous_const.dist he) continuous_const)
  let S := {t : ℝ | c/r < |t|}
  have he : meridian p ⁻¹' capPair c r (p : E) = univ ×ˢ S := by
    ext ⟨u,t⟩
    simp only [mem_preimage, meridian_mem_capPair_iff p u t hc hr h, mem_prod, mem_univ, true_and]
    rfl
  rw [← hlaw, measureReal_def, Measure.map_apply (continuous_meridian p).measurable
    hs.measurableSet, he]
  change (ν.prod (cotangentLaw d K)).real (univ ×ˢ S) = _
  rw [measureReal_prod_prod, probReal_univ, one_mul]
  exact cotangent_two_tails hd hK (div_pos hc hr).le

/-- The balanced estimate for the actual polar. Besides the sampling law,
the inputs are a measurable maximizing selector, its fixed-point mean and
the spectral moment bound. The nonnegative support, pointwise weight bound,
integrability and polar area formula are consequences. -/
theorem balanced_polar_measure [FiniteDimensional ℝ E] {q z t : ℝ}
    (hd : 2 ≤ d) (hK : 0 ≤ K) (hlaw : HasCotangentLaw μ p ν d K)
    (hc : c ≤ 1) (ht : 0 < t+c) (hq : 0 < q) (hz : q ≤ z)
    (hA : IsCompact A) (hne : A.Nonempty) (hunit : ∀ b ∈ A, ‖b‖ = 1)
    (hpos : ∀ b ∈ A, 0 < ⟪(p : E), b⟫_ℝ)
    (a : TangentDirections p → E) (ha : ∀ u, a u ∈ A) (hma : Measurable a)
    (hmax : ∀ u : TangentDirections p, ∀ b ∈ A,
      ⟪(u : E), b⟫_ℝ / ⟪(p : E), b⟫_ℝ ≤ ⟪(u : E), a u⟫_ℝ / ⟪(p : E), a u⟫_ℝ)
    (hmean : (∫ u, a u ∂ν) = z • (p : E))
    (hspec : c ≤ z^2 + c*(1-z^2) - (t+c)*(∫ u, ⟪(u : E), a u⟫_ℝ ∂ν)^2) :
    q / (2 * Real.sqrt ((t+c)/(1+t))) * balancedCap d K (Real.sqrt ((1-c)/(t+c))) ≤
      μ.real (positivePolar A) := by
  let w (u : TangentDirections p) := ⟪(p : E), a u⟫_ℝ
  let h := polarSlope A p
  have hp (u) : 0 < w u := hpos _ (ha u)
  have heq (u) : h u = ⟪(u : E), a u⟫_ℝ / w u := by
    let f (b : E) := ⟪(u : E), b⟫_ℝ / ⟪(p : E), b⟫_ℝ
    have hg : IsGreatest (f '' A) (f (a u)) :=
      ⟨⟨a u, ha u, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmax u b hb⟩
    exact hg.csSup_eq
  have hdot (u : TangentDirections p) : ⟪(u : E), a u⟫_ℝ = w u * h u := by
    rw [heq, mul_div_cancel₀ _ (hp u).ne']
  have ia : Integrable a ν := Integrable.of_bound hma.aestronglyMeasurable 1
    (Eventually.of_forall fun u => (hunit _ (ha u)).le)
  have iw : Integrable w ν := ia.const_inner (𝕜 := ℝ) (p : E)
  have hw : (∫ u, w u ∂ν) = z := by
    unfold w
    rw [integral_inner ia, hmean, real_inner_smul_self_right, p.property, mul_one, mul_one]
  have hh (u) : 0 ≤ h u := by
    have hint : (∫ v, ⟪(u : E), a v⟫_ℝ ∂ν) ≤ ∫ v, h u * w v ∂ν := by
      apply integral_mono (ia.const_inner _) (iw.const_mul _)
      intro v
      apply (div_le_iff₀ (hp v)).mp
      rw [heq]
      exact hmax u (a v) (ha v)
    rw [integral_const_mul, hw, integral_inner ia, hmean, real_inner_smul_right,
      real_inner_comm, u.property.2, mul_zero] at hint
    exact nonneg_of_mul_nonneg_left hint (hq.trans_le hz)
  have im : Integrable (fun u => w u * h u) ν := by
    simp_rw [← hdot]
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun u => ?_)
    simpa only [u.property.1, hunit _ (ha u), one_mul] using
      norm_inner_le_norm (𝕜 := ℝ) (u : E) (a u)
  have hweight (u) : w u * Real.sqrt (1 + (h u)^2) ≤ 1 :=
    balanced_weight u.property.1 p.property (hunit _ (ha u)) u.property.2 rfl (hdot u)
  have hd' := one_lt_two.trans_le hd
  simp_rw [hdot] at hspec
  exact balanced_polar_bound hd hK hc ht hq hz hh (fun u => (hp u).le) hweight iw im
    (integrable_polar_cap hd' hK hA hne hpos) hw hspec (polar_integral hd' hK hlaw hA hne hpos)

end BorsukParity
