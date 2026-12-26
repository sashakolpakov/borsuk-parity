module

public import BorsukParity.Asymptotic
public import BorsukParity.Latitude
public import BorsukParity.Targets
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-! Retaining pairs in §14. On the joint space, the five errors are W·L,
h(U)−μ, h(V)−μ, h_A(U)−E h_A(U) and h_A(V)−E h_A(U). The first three
are tested on both sides, the last two only from above. No independence
between the errors or the pole height is needed. -/

open MeasureTheory Set Filter
open scoped Topology

namespace BorsukParity

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {w : Ω → ℝ} {e : Fin 5 → Ω → ℝ} {z ε L : ℝ} {m d : ℕ}

/-- The retention conditions, using z for the mean pole height. -/
def retainedPairs (w : Ω → ℝ) (e : Fin 5 → Ω → ℝ) (z ε : ℝ) : Set Ω :=
  {x | z - ε ≤ w x ∧ ∀ i, (if i.val < 3 then |e i x| else e i x) ≤ ε}

/-- A height between zero and one falls no more than ε below its mean
with probability at least ε/(1+ε). -/
theorem height_probability (hε : 0 < ε) (hw : Measurable w)
    (hb : ∀ x, w x ∈ Icc (0 : ℝ) 1) (hz : (∫ x, w x ∂ν) = z) :
    ε / (1+ε) ≤ ν.real {x | z-ε ≤ w x} := by
  let S := {x | z-ε ≤ w x}
  have hs : MeasurableSet S := measurableSet_le measurable_const hw
  have iw : Integrable w ν := Integrable.of_bound hw.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]; exact (hb x).2)
  have hz' : 0 ≤ z := hz ▸ integral_nonneg (fun x => (hb x).1)
  have hi := (integrable_const (μ := ν) (1+ε)).indicator hs
  have hpt (x : Ω) : w x ≤ z-ε + S.indicator (fun _ => 1+ε) x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      linarith only [hz', (hb x).2]
    · rw [indicator_of_notMem hx, add_zero]
      exact le_of_not_ge hx
  have h := integral_mono iw ((integrable_const _).fun_add hi) hpt
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    integral_indicator_const _ hs, smul_eq_mul, hz] at h
  rw [div_le_iff₀ (by positivity : 0 < 1+ε)]
  change ε ≤ ν.real S * (1+ε)
  linarith only [h]

/-- Chebyshev and the union bound give a nonasymptotic estimate.
Each second moment is bounded by L/m. -/
theorem retained_probability (hε : 0 < ε) (hw : Measurable w)
    (hb : ∀ x, w x ∈ Icc (0 : ℝ) 1) (hz : (∫ x, w x ∂ν) = z)
    (hi : ∀ i, Integrable (fun x => e i x ^ 2) ν)
    (hmom : ∀ i, (∫ x, e i x ^ 2 ∂ν) ≤ L / m) :
    ε/(1+ε) - 5 * (L/m / ε^2) ≤ ν.real (retainedPairs w e z ε) := by
  let B (i : Fin 5) := {x | ε^2 ≤ e i x ^ 2}
  have hB (i) : ν.real (B i) ≤ L/m / ε^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x => sq_nonneg (e i x)) (hi i) (ε^2)).trans (hmom i)
  have hu : ν.real (⋃ i, B i) ≤ 5 * (L/m / ε^2) := by
    apply (measureReal_iUnion_fintype_le _).trans
    apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => hB i).trans
    simp
  have hsub : {x | z-ε ≤ w x} ⊆ retainedPairs w e z ε ∪ ⋃ i, B i := by
    intro x hx
    by_cases h : x ∈ ⋃ i, B i
    · exact Or.inr h
    refine Or.inl ⟨hx, fun i => ?_⟩
    have hlt : e i x ^ 2 < ε^2 := lt_of_not_ge fun hge => h (mem_iUnion.mpr ⟨i, hge⟩)
    have habs : |e i x| ≤ ε := (sq_le_sq.mp hlt.le).trans_eq (abs_of_pos hε)
    split
    · exact habs
    · exact (le_abs_self _).trans habs
  rw [sub_le_iff_le_add]
  exact (height_probability hε hw hb hz).trans ((measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hu)))

/-- The fourth-root tolerance m^(-1/4) used in the latitude argument. -/
noncomputable def retentionTolerance (m : ℕ) := Real.sqrt (Real.sqrt (m : ℝ)⁻¹)

theorem retentionTolerance_tendsto : Tendsto retentionTolerance atTop (𝓝 0) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.sqrt.sqrt
  simpa only [Real.sqrt_zero, retentionTolerance, Pi.inv_def] using! h

private theorem retentionTolerance_fourth (m : ℕ) :
    retentionTolerance m ^ 4 = (m : ℝ)⁻¹ := by
  unfold retentionTolerance
  rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

/-- For m = d−1 and large d the retained fraction is at least 1/(4d).
The explicit smallness test here is uniform over all the contact sets. -/
theorem retained_probability_lower (hm : 0 < m) (hmd : m ≤ d)
    (hsmall : 20 * L * retentionTolerance m ≤ 1)
    (hw : Measurable w) (hb : ∀ x, w x ∈ Icc (0 : ℝ) 1) (hz : (∫ x, w x ∂ν) = z)
    (hi : ∀ i, Integrable (fun x => e i x ^ 2) ν)
    (hmom : ∀ i, (∫ x, e i x ^ 2 ∂ν) ≤ L / m) :
    1/(4*(d : ℝ)) ≤ ν.real (retainedPairs w e z (retentionTolerance m)) := by
  let ε := retentionTolerance m
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have he : 0 < ε := by unfold ε retentionTolerance; positivity
  have he1 : ε ≤ 1 := by
    unfold ε retentionTolerance
    apply Real.sqrt_le_iff.mpr
    refine ⟨zero_le_one, ?_⟩
    simp only [one_pow]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using inv_le_one_of_one_le₀ hm'⟩
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (hm.trans_le hmd)
  have hlow : 1/(d : ℝ) ≤ ε := by
    refine (one_div_le_one_div_of_le (Nat.cast_pos.mpr hm : 0 < (m:ℝ)) (Nat.cast_le.mpr hmd) |>.trans ?_)
    rw [one_div, ← retentionTolerance_fourth]
    exact pow_le_of_le_one he.le he1 (by decide)
  have ha : ε/2 ≤ ε/(1+ε) := div_le_div_of_nonneg_left he.le (by positivity) (by linarith)
  have hcost : L/m / ε^2 = L * ε^2 := by
    rw [div_eq_iff (sq_pos_of_pos he).ne', div_eq_mul_inv, ← retentionTolerance_fourth]
    change L * ε^4 = _
    ring
  apply le_trans _ (retained_probability he hw hb hz hi hmom)
  rw [hcost, show 1 / (4*(d : ℝ)) = (1/d) / 4 by ring]
  change 20 * L * ε ≤ 1 at hsmall
  linarith only [hlow, ha, mul_le_mul_of_nonneg_right hsmall he.le]

/-- F is the expected cap integrand after conditioning on the sampled pair.
The sampling argument needs a lower bound on F only on the retained event.
The factor 1/2 is the polar normalization. -/
def RetainedPolarInput (m : ℕ) (L : ℝ) (P : ℝ → Prop) (area : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω), IsProbabilityMeasure ν ∧
    ∃ (w : Ω → ℝ) (e : Fin 5 → Ω → ℝ) (z : ℝ) (F : Ω → ℝ),
      Measurable w ∧ (∀ x, w x ∈ Icc (0 : ℝ) 1) ∧ (∫ x, w x ∂ν) = z ∧
      (∀ i, Integrable (fun x => e i x ^ 2) ν) ∧ (∀ i, (∫ x, e i x ^ 2 ∂ν) ≤ L / m) ∧
      Integrable F ν ∧ (∀ x, 0 ≤ F x) ∧
      (∀ x ∈ retainedPairs w e z (retentionTolerance m), P (F x)) ∧
      (∫ x, F x ∂ν) / 2 ≤ area

/-- Integrating the conditional estimate costs a factor of at most 8d,
including the factor two in the polar formula. -/
theorem retained_polar_lower {p area : ℝ} (hp : 0 ≤ p)
    (hm : 0 < m) (hmd : m ≤ d) (hsmall : 20 * L * retentionTolerance m ≤ 1)
    (h : RetainedPolarInput m L (fun t => p ≤ t) area) : p / (8 * (d : ℝ)) ≤ area := by
  obtain ⟨Ω, mΩ, ν, prob, w, e, z, F, hw, hb, hz, hi, hmom, iF, hF, hlo, harea⟩ := h
  have hret := retained_probability_lower hm hmd hsmall hw hb hz hi hmom
  have hsub : retainedPairs w e z (retentionTolerance m) ⊆ {x | p ≤ F x} := fun _ hx => hlo _ hx
  have hprob := hret.trans (measureReal_mono hsub)
  have hmean := (mul_le_mul_of_nonneg_left hprob hp).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hF) iF p)
  rw [show p / (8 * (d : ℝ)) = p * (1 / (4 * (d : ℝ))) / 2 by ring]
  exact (div_le_div_of_nonneg_right hmean zero_le_two).trans harea

/-- Uniform moment control and a conditional estimate on the retained pairs
are sufficient for the partition, multiple-cover and illumination rates. -/
theorem latitude_estimate_of_retained_pairs {a : ℕ → ℝ} (L : ℝ)
    (ha : Tendsto a atTop (𝓝 1.18468))
    (h : ∀ᶠ d : ℕ in atTop, ∃ μ : Measure (Directions (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μ ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin d)), IsCompact A → A.Nonempty →
        (∀ x ∈ A, ‖x‖ = 1) → (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1 + 2*(1/(d : ℝ))) →
          (a d ^ d)⁻¹ / 2 ≤ μ.real (positivePolar A) ∨
          RetainedPolarInput (d-1) L (fun t => (a d ^ d)⁻¹ ≤ t) (μ.real (positivePolar A))) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1.18468) ∧ LatitudeEstimate c := by
  refine latitude_estimate_of_subexponential_loss (L := fun d => 8 * d) ha ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with d hd
    exact mul_pos (by norm_num) (Nat.cast_pos.mpr hd)
  · have ho := ((Asymptotics.isLittleO_const_id_atTop (Real.log 8)).add
      Real.isLittleO_log_id_atTop).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
    refine ho.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with d hd
    rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (Nat.cast_pos.mpr hd).ne']
    rfl
  · have ht : Tendsto (fun d : ℕ => 20 * L * retentionTolerance (d-1)) atTop (𝓝 0) := by
      simpa only [mul_zero] using!
        (retentionTolerance_tendsto.comp (tendsto_sub_atTop_nat 1)).const_mul (20*L)
    filter_upwards [eventually_gt_atTop 1, h, ht.eventually (gt_mem_nhds zero_lt_one),
      ha.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1.18468))] with d hd hm hs hap
    obtain ⟨μ, hμ, hpol⟩ := hm
    refine ⟨μ, hμ, fun A hA hne hunit hdist => ?_⟩
    rw [mul_inv_rev, ← div_eq_mul_inv]
    have hpos := inv_nonneg.mpr (pow_nonneg hap.le d)
    rcases hpol A hA hne hunit hdist with hu | hu
    · have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
      exact (div_le_div_of_nonneg_left hpos zero_lt_two (by linarith)).trans hu
    · exact retained_polar_lower hpos (Nat.sub_pos_of_lt hd) (Nat.sub_le d 1) hs.le hu

private theorem latitude_near_interval {a b x : ℝ} (hab : a ≤ b) (hε : 0 ≤ ε)
    (hx : x ∈ Icc (a-ε) (b+ε)) : ∃ y ∈ Icc a b, dist x y ≤ ε := by
  obtain ⟨hl, hr⟩ := hx
  rcases lt_or_ge x a with h|h
  · exact ⟨a, ⟨le_rfl, hab⟩, by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr h)]; linarith⟩
  rcases lt_or_ge b x with hb|hb
  · exact ⟨b, ⟨hab, le_rfl⟩, by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hb)]; linarith⟩
  exact ⟨x, ⟨h, hb⟩, by simpa only [dist_self] using hε⟩

/-- A single positive tolerance suffices for perturbations of the rectangle
and of the two factors in the latitude estimate. This uses the strict
inequality on the entire compact rectangle. -/
theorem latitude_uniform_margin :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ y : ℝ, μ ∈ Icc (0.635-δ) (0.643595+δ) →
      y ∈ Icc (1.27-δ) (1.415+δ) →
      (latitudeG μ y + δ) * (1 + latitudeH μ y ^ 2 / latitudeD μ y + δ) < 1.18468^2 := by
  let K := (Icc (0.635 : ℝ) 0.643595) ×ˢ (Icc (1.27 : ℝ) 1.415) ×ˢ ({0} : Set ℝ)
  let D (x : ℝ × ℝ × ℝ) := latitudeD x.1 x.2.1
  let F (x : ℝ × ℝ × ℝ) := (latitudeG x.1 x.2.1 + x.2.2) *
    ((1+x.2.2) * D x + latitudeH x.1 x.2.1 ^ 2)
  let U := {x | 0 < D x} ∩ {x | F x < 1.18468^2 * D x}
  have hc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  have hd : Continuous D := by unfold D latitudeD; fun_prop
  have hf : Continuous F := by unfold F latitudeG latitudeH; fun_prop
  have ho : IsOpen U := (isOpen_lt continuous_const hd).inter
    (isOpen_lt hf (continuous_const.mul hd))
  have heq (μ y t : ℝ) (hp : 0 < latitudeD μ y) :
      F (μ, y, t) = (latitudeG μ y + t) * (1 + latitudeH μ y ^ 2 / latitudeD μ y + t) *
        latitudeD μ y := by
    dsimp only [F, D]
    field_simp
    ring
  have hsub : K ⊆ U := by
    rintro ⟨μ,y,t⟩ ⟨⟨ha,hb⟩, ⟨hl,hr⟩, ht⟩
    change t = 0 at ht
    subst t
    have hp : 0 < latitudeD μ y := by
      have hy := pow_le_pow_left₀ (by norm_num) hl 2
      unfold latitudeD
      linarith only [ha, hy]
    refine ⟨hp, ?_⟩
    change F (μ,y,0) < 1.18468^2 * latitudeD μ y
    rw [heq μ y 0 hp, add_zero, add_zero]
    exact mul_lt_mul_of_pos_right (latitude_bound ha hb hl hr) hp
  obtain ⟨δ, hδ, hU⟩ := hc.exists_cthickening_subset_open ho hsub
  refine ⟨δ, hδ, fun μ y hμ hy => ?_⟩
  obtain ⟨μ', hm', hm⟩ := latitude_near_interval (by norm_num) hδ.le hμ
  obtain ⟨y', hy', hyy⟩ := latitude_near_interval (by norm_num) hδ.le hy
  have hdist : dist (μ,y,δ) (μ',y',(0:ℝ)) ≤ δ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_le hm (max_le hyy (by simp [abs_of_pos hδ]))
  have hu : (μ,y,δ) ∈ U := hU (Metric.mem_cthickening_of_dist_le (μ,y,δ) (μ',y',(0:ℝ)) δ K
    ⟨hm',hy',rfl⟩ hdist)
  obtain ⟨hp,hlt⟩ : 0 < latitudeD μ y ∧ F (μ,y,δ) < 1.18468^2 * latitudeD μ y := hu
  rw [heq μ y δ hp] at hlt
  exact (mul_lt_mul_iff_left₀ hp).mp hlt


/-- Data on a retained pair. The two intervals have common half-width r.
The hypothesis on h is a support bound throughout the target rectangle. -/
def LatitudeTarget (d : ℕ) (ε F : ℝ) : Prop :=
  ∃ μ y a b : ℝ, μ ∈ Icc (0.635-ε) (0.643595+ε) ∧ y ∈ Icc (1.27-ε) (1.415+ε) ∧
    0 < a ∧ a ≤ latitudeG μ y + ε ∧ b ≤ 1 + latitudeH μ y ^ 2 / latitudeD μ y + ε ∧
    ∃ (x v u r C K : ℝ) (X Y : Measure ℝ) (h : ℝ × ℝ → ℝ),
      IsProbabilityMeasure X ∧ IsProbabilityMeasure Y ∧
      1/d ≤ r ∧ 1/2 ≤ C ∧ 1/2 ≤ K ∧
      a⁻¹ ≤ 1 - (|v|+r)^2 ∧ 0 ≤ u ∧ 1 + (u+r)^2 ≤ b ∧
      X.real (Icc (x-r) (x+r)) = r ∧
      Y.real (Icc (v-r) (v+r)) = ∫ t in Icc (v-r) (v+r), C * (1-t^2)^(((d:ℝ)-5)/2) ∧
      Integrable (fun t => balancedCap d K (h t)) (X.prod Y) ∧
      (∀ t ∈ Icc (x-r) (x+r) ×ˢ Icc (v-r) (v+r), h t ≤ u) ∧
      (∫ t, balancedCap d K (h t) ∂X.prod Y) ≤ F

/-- Even with the interval probabilities and cap prefactor included,
the conditional estimate loses only a factor 2d³. -/
theorem latitude_conditional_expectation :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℕ) (ε F : ℝ), 5 ≤ d → ε ≤ δ →
      LatitudeTarget d ε F → (2 * (d:ℝ)^3 * 1.18468 ^ d)⁻¹ ≤ F := by
  obtain ⟨δ, hδ, hbound⟩ := latitude_uniform_margin
  refine ⟨δ, hδ, ?_⟩
  rintro d ε F hd he ⟨μ, y, a, b, hm, hy, ha, ha', hb', x, v, u, r, C, K, X, Y, h,
    hX, hY, hr, hC, hK, hv, hu, hb₀, hx, hv', hi, hs, hF⟩
  have hb : 0 < b := (by positivity : 0 < 1 + (u+r)^2).trans_le hb₀
  have hab : a * b < 1.18468^2 := by
    have h1 := ha'.trans (add_le_add_right he _)
    have h2 := hb'.trans (add_le_add_right he _)
    exact (mul_le_mul h1 h2 hb.le (ha.le.trans h1)).trans_lt (hbound μ y
      (Icc_subset_Icc (sub_le_sub_left he _) (add_le_add_right he _) hm)
      (Icc_subset_Icc (sub_le_sub_left he _) (add_le_add_right he _) hy))
  have hsqrt : Real.sqrt (a*b) < 1.18468 := (Real.sqrt_lt' (by norm_num)).mpr hab
  have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hr' : 0 ≤ r := le_trans (by positivity) hr
  have hl := (latitude_target_integral hd' hC (by linarith : 0 ≤ K) hr' ha hv hx hv'
    hu hb₀ hi hs).trans hF
  rw [Real.rpow_neg (by positivity), Real.rpow_div_two_eq_sqrt _ (by positivity),
    Real.rpow_natCast] at hl
  refine le_trans ?_ hl
  rw [mul_inv]
  apply mul_le_mul _ (inv_anti₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) hsqrt.le d)) (by positivity) (by nlinarith [pow_nonneg hr' 3])
  rw [mul_inv, ← inv_pow, ← one_div (d:ℝ), ← one_div (2:ℝ)]
  exact mul_le_mul hK (pow_le_pow_left₀ (by positivity) hr 3) (by positivity) (by linarith)

/-- The unconditional averaging and counting steps add a further factor
8d. A loss of 16d⁴ has no effect on the limiting exponential base. -/
theorem latitude_estimate_of_targets {err : ℕ → ℝ} (L : ℝ)
    (he : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ d : ℕ in atTop, ∃ μ : Measure (Directions (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μ ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin d)), IsCompact A → A.Nonempty →
        (∀ x ∈ A, ‖x‖ = 1) → (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1 + 2*(1/(d : ℝ))) →
          (1.18468 ^ d)⁻¹ / 2 ≤ μ.real (positivePolar A) ∨
          RetainedPolarInput (d-1) L (LatitudeTarget d (err d)) (μ.real (positivePolar A))) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1.18468) ∧ LatitudeEstimate c := by
  obtain ⟨δ, hδ, hlo⟩ := latitude_conditional_expectation
  refine latitude_estimate_of_polynomial_loss (A := 16) (by norm_num) 4 ?_
  have ht : Tendsto (fun d : ℕ => 20 * L * retentionTolerance (d-1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using!
      (retentionTolerance_tendsto.comp (tendsto_sub_atTop_nat 1)).const_mul (20*L)
  filter_upwards [eventually_ge_atTop 5, h, he.eventually (gt_mem_nhds hδ),
    ht.eventually (gt_mem_nhds zero_lt_one)] with d hd hμ herr hsmall
  obtain ⟨μ, hμ, hpatch⟩ := hμ
  refine ⟨μ, hμ, fun A hA hne hu hdiam => ?_⟩
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  rcases hpatch A hA hne hu hdiam with hdir | hret
  · apply le_trans _ hdir
    rw [div_eq_mul_inv, ← mul_inv, mul_comm (1.18468^d)]
    apply inv_anti₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith [one_le_pow₀ hd' (n := 4)]) (by positivity)
  · have heq : (16 * (d:ℝ)^4 * 1.18468^d)⁻¹ =
        (2 * (d:ℝ)^3 * 1.18468^d)⁻¹ / (8*(d:ℝ)) := by
      rw [div_eq_mul_inv, ← mul_inv]
      congr 1
      ring
    rw [heq]
    apply retained_polar_lower (by positivity) (by omega : 0 < d-1) (by omega) hsmall.le
    obtain ⟨Ω, mΩ, ν, prob, w, e, z, F, hw, hb, hz, hi, hmom, iF, hF, htar, harea⟩ := hret
    exact ⟨Ω, mΩ, ν, prob, w, e, z, F, hw, hb, hz, hi, hmom, iF, hF,
      fun x hx => hlo d _ _ hd herr.le (htar x hx), harea⟩

end BorsukParity
