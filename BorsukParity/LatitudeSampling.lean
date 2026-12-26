module

public import BorsukParity.LatitudeFrame
public import BorsukParity.LatitudeMean

@[expose] public section

/-! Reduction to sampling and second moments on the tangent sphere.
Only the three marginal laws enter the proof. The first two control the
probability of retention, and the third reassembles the polar integral. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace BorsukParity

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : Set E} {d : ℕ} {K z c L : ℝ} {p : Directions E} {g : E → E}

private theorem support_lipschitz (hf : A.Finite) (hne : A.Nonempty)
    (hu : ∀ a ∈ A, ‖a‖ = 1) {b : E → ℝ} (hb : ∀ a ∈ A, 1/3 ≤ b a) :
    LipschitzWith 3 (fun u : E => sSup ((fun a => ⟪u,a⟫_ℝ / b a) '' A)) := by
  let f (u : E) := sSup ((fun a => ⟪u,a⟫_ℝ / b a) '' A)
  have ht (u v : E) : f u - f v ≤ 3 * ‖u-v‖ := by
    rw [sub_le_iff_le_add]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    have hv : ⟪v,a⟫_ℝ / b a ≤ f v :=
      le_csSup (hf.image _).bddAbove (mem_image_of_mem _ ha)
    have h1 : ⟪u-v,a⟫_ℝ ≤ ‖u-v‖ := (real_inner_le_norm _ _).trans_eq (by rw [hu _ ha,mul_one])
    rw [inner_sub_left] at h1
    apply le_trans _ (add_le_add le_rfl hv)
    rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ (by linarith [hb a ha])]
    linarith only [h1,mul_le_mul_of_nonneg_left (hb a ha) (norm_nonneg (u-v))]
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [Real.dist_eq,dist_eq_norm]
  norm_num only [NNReal.coe_ofNat]
  exact abs_sub_le_iff.mpr ⟨ht _ _, by rw [norm_sub_rev]; exact ht _ _⟩

private theorem raw_diameter {r : ℝ} (hne : A.Nonempty)
    (hdiam : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ 1+2*r) (u : E) (hu : ‖u‖ = 1) :
    rawSupport A u + rawSupport A (-u) ≤ 1+2*r := by
  rw [← le_sub_iff_add_le]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨a,ha,rfl⟩
  rw [le_sub_comm]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨b,hb,rfl⟩
  have h := real_inner_le_norm u (a-b)
  rw [inner_sub_right,hu,one_mul,← dist_eq_norm] at h
  dsimp only
  rw [inner_neg_left]
  linarith only [h,hdiam a ha b hb]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure (TangentDirections p)} [IsProbabilityMeasure ν]
  {ρ : Measure E} {X Y : Measure ℝ}

/-- A support function with a measurable choice of exposing vector.
The bound three covers the unscaled and the projected contacts. -/
def HasSupportSelector (h : E → ℝ) : Prop :=
  ∃ a : E → E, Measurable a ∧ (∀ u, ‖a u‖ ≤ 3) ∧
    (∀ u, h u = ⟪u,a u⟫_ℝ) ∧ ∀ u v, ⟪v,a u⟫_ℝ ≤ h v

private theorem raw_selector (hf : A.Finite) (hn : A.Nonempty) (hu : ∀ a ∈ A, ‖a‖ = 1) :
    HasSupportSelector (rawSupport A) := by
  obtain ⟨g,mg,hg,hm,_⟩ := choose_maximizer hf hn (fun u a : E => ⟪u,a⟫_ℝ)
    (fun _ h => measurable_id.inner h)
  refine ⟨g,mg,fun u => by rw [hu _ (hg u)]; norm_num,?_,?_⟩
  · intro u
    have he : IsGreatest ((fun a => ⟪u,a⟫_ℝ) '' A) ⟪u,g u⟫_ℝ :=
      ⟨⟨_,hg u,rfl⟩,by rintro _ ⟨x,hx,rfl⟩; exact hm u _ hx⟩
    exact he.csSup_eq
  · exact fun u v => le_csSup (hf.image _).bddAbove (mem_image_of_mem _ (hg u))

private theorem projected_selector (hb : IsBalancedPole A c ρ (p:E) z g)
    (hf : A.Finite) (hu : ∀ a ∈ A, ‖a‖ = 1) (hc : 1/3 ≤ c) :
    HasSupportSelector (tangentSupport A (p:E)) := by
  let a (u : E) := (⟪(p:E),g u⟫_ℝ)⁻¹ • g u
  have he (u v : E) : ⟪v,a u⟫_ℝ = slopeAt (p:E) v (g u) := by
    unfold a; rw [real_inner_smul_right,slopeAt,div_eq_inv_mul]
  have ma : Measurable a := (measurable_const.inner hb.measurable).inv.smul hb.measurable
  refine ⟨a,ma,?_,?_,?_⟩
  · intro u
    have h := hc.trans (hb.height _ (hb.mem u))
    have hp : 0 < ⟪(p:E),g u⟫_ℝ := by linarith
    unfold a
    rw [norm_smul,hu _ (hb.mem u),mul_one,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
  · intro u
    rw [he]
    have hg : IsGreatest (slopeAt (p:E) u '' A) (slopeAt (p:E) u (g u)) :=
      ⟨⟨_,hb.mem u,rfl⟩,by rintro _ ⟨x,hx,rfl⟩; exact hb.maximal u _ hx⟩
    exact hg.csSup_eq
  · intro u v
    rw [he]
    exact le_csSup (hf.image _).bddAbove (mem_image_of_mem _ (hb.mem u))

/-- Spherical Poincaré bound restricted to the support functions in use. -/
def LatitudeVariance (ν : Measure (TangentDirections p)) (d : ℕ) (L : ℝ) : Prop :=
  ∀ h : E → ℝ, LipschitzWith 3 h → HasSupportSelector h →
    (∫ u, (h (u : E) - ∫ v, h (v : E) ∂ν)^2 ∂ν) ≤ L / (↑(d-1) : ℝ)

/-- A joint frame law. The only non-marginal moment used is that of
the coordinate α along the residual direction. -/
def HasLatitudeFrames (ν : Measure (TangentDirections p)) (g : E → E)
    (X Y : Measure ℝ) (d : ℕ) (L : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (η : Measure Ω), IsProbabilityMeasure η ∧
    ∃ f : Ω → LatitudeFrame (p : E) g,
      MeasurePreserving (fun x => (f x).U) η (ν.map (fun u : TangentDirections p => (u : E))) ∧
      MeasurePreserving (fun x => (f x).V) η (ν.map (fun u : TangentDirections p => (u : E))) ∧
      MeasurePreserving (fun x : Ω × ℝ × ℝ =>
        latitudeSample (f x.1).U (f x.1).L (f x.1).B x.2)
        (η.prod (X.prod Y)) (ν.map (fun u : TangentDirections p => (u : E))) ∧
      Integrable (fun x => (f x).α^2) η ∧
      (∫ x, (f x).α^2 ∂η) ≤ L / (↑(d-1) : ℝ)

private theorem tangent_integrable {k : E → ℝ} (hk : Continuous k) :
    Integrable (fun u : TangentDirections p => k (u : E)) ν := by
  have hi := (isCompact_sphere (0:E) 1).image hk
  obtain ⟨M,hM⟩ := hi.isBounded.exists_norm_le
  refine Integrable.of_bound (hk.measurable.comp measurable_subtype_coe).aestronglyMeasurable
    M (Eventually.of_forall fun u => ?_)
  exact hM _ (mem_image_of_mem _ (show (u:E) ∈ Metric.sphere (0:E) 1 by
    rw [Metric.mem_sphere,dist_zero_right,u.property.1]))

variable {Ω : Type} [MeasurableSpace Ω] {η : Measure Ω} {U : Ω → E}

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure ν] in
private theorem sphere_marginal
    (hm : MeasurePreserving U η (ν.map (fun u : TangentDirections p => (u : E))))
    {k : E → ℝ} (hk : Measurable k) :
    (∫ x, k (U x) ∂η) = ∫ u, k (u : E) ∂ν := by
  rw [← integral_map hm.measurable.aemeasurable hk.aestronglyMeasurable, hm.map_eq,
    integral_map measurable_subtype_coe.aemeasurable hk.aestronglyMeasurable]

private theorem variance_marginal
    (hm : MeasurePreserving U η (ν.map (fun u : TangentDirections p => (u : E))))
    (hv : LatitudeVariance ν d L)
    {k : E → ℝ} (hk : LipschitzWith 3 k) (hs : HasSupportSelector k) :
    Integrable (fun x => (k (U x) - ∫ v, k (v : E) ∂ν)^2) η ∧
    (∫ x, (k (U x) - ∫ v, k (v : E) ∂ν)^2 ∂η) ≤ L / (↑(d-1) : ℝ) := by
  let φ (u : E) := (k u - ∫ v, k (v : E) ∂ν)^2
  have hφ : Continuous φ := (hk.continuous.sub continuous_const).pow 2
  change Integrable (φ ∘ U) η ∧ (∫ x, φ (U x) ∂η) ≤ _
  rw [hm.integrable_comp hφ.measurable.aestronglyMeasurable,
    integrable_map_measure hφ.measurable.aestronglyMeasurable measurable_subtype_coe.aemeasurable,
    sphere_marginal hm hφ.measurable]
  exact ⟨tangent_integrable hφ,hv k hk hs⟩

private theorem cap_integrable (hd : 2 ≤ (d:ℝ)) (hK : 0 ≤ K)
    {β : Type} [MeasurableSpace β] {θ : Measure β} [IsProbabilityMeasure θ]
    {k : β → ℝ} (hk : Measurable k) :
    Integrable (fun x => balancedCap d K (k x)) θ := by
  have hc : Continuous (balancedCap d K) := continuous_iff_continuousAt.mpr fun x =>
    (balancedCap_deriv hd K x).continuousAt
  have := finite_cotangentLaw (one_lt_two.trans_le hd) hK
  refine Integrable.of_bound (hc.measurable.comp hk).aestronglyMeasurable
    (2*(cotangentLaw d K).real univ) (Eventually.of_forall fun x => ?_)
  change ‖balancedCap d K (k x)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (balancedCap_nonneg hK _)]
  have ht := measureReal_mono (μ := cotangentLaw d K) (subset_univ (Ioi (k x)))
  rw [cotangent_tail d hK] at ht
  linarith

variable {r ε C : ℝ} [IsProbabilityMeasure X] [IsProbabilityMeasure Y]

private theorem retained_of_marginals
    (hd : 2 ≤ (d:ℝ)) (hK : 1/2 ≤ K)
    (hb : IsBalancedPole A c ρ (p : E) z g)
    (hf : A.Finite) (hu : ∀ a ∈ A, ‖a‖ = 1)
    (hpair : ∀ a ∈ A, ∀ b ∈ A, c ≤ ⟪a,b⟫_ℝ)
    (he : ε = retentionTolerance (d-1)) (hc : 1/2-ε ≤ c)
    (hε : 0 ≤ ε) (hε' : ε ≤ 0.00001)
    (hμ : (∫ u, tangentSupport A (p:E) (u:E) ∂ν) ∈ Icc (0.635:ℝ) 0.643595)
    (hR : (∫ u, rawSupport A (u:E) ∂ν) ≤ 1/2+ε)
    (hw : (∫ u, ⟪(p:E),g (u:E)⟫_ℝ ∂ν) = z)
    (hlip : LipschitzWith 3 (tangentSupport A (p:E)))
    (hlip' : LipschitzWith 3 (rawSupport A))
    (hv : LatitudeVariance ν d L)
    (hr : 1/(d:ℝ) ≤ r) (hr' : r ≤ ε) (hC : 1/2 ≤ C)
    (hx : ∀ x : ℝ, |x| ≤ 0.9 → X.real (Icc (x-r) (x+r)) = r)
    (hy : ∀ v : ℝ, |v| ≤ 0.5 → Y.real (Icc (v-r) (v+r)) =
      ∫ t in Icc (v-r) (v+r), C * (1-t^2)^(((d:ℝ)-5)/2))
    (hs : HasLatitudeFrames ν g X Y d L) :
    RetainedPolarInput (d-1) L (LatitudeTarget d (400*ε))
      ((∫ u, balancedCap d K (polarSlope A p u) ∂ν) / 2) := by
  obtain ⟨Ω, mΩ, η, prob, f, hU, hV, hZ, iα, hα⟩ := hs
  let μ := ∫ u, tangentSupport A (p:E) (u:E) ∂ν
  let R := ∫ u, rawSupport A (u:E) ∂ν
  have heq (u : E) : tangentSupport A (p:E) u = slopeAt (p:E) u (g u) := by
    have hg : IsGreatest (slopeAt (p:E) u '' A) (slopeAt (p:E) u (g u)) :=
      ⟨⟨_,hb.mem u,rfl⟩,by rintro _ ⟨a,ha,rfl⟩; exact hb.maximal _ _ ha⟩
    exact hg.csSup_eq
  have sh := projected_selector hb hf hu (by linarith)
  have sr := raw_selector hf ⟨_,hb.mem 0⟩ hu
  have h1 := variance_marginal hU hv hlip sh
  have h2 := variance_marginal hV hv hlip sh
  have h3 := variance_marginal hU hv hlip' sr
  have h4 := variance_marginal hV hv hlip' sr
  have hμ' : μ = ∫ u, slopeAt (p:E) (u:E) (g (u:E)) ∂ν := by
    unfold μ; simp_rw [heq]
  simp_rw [heq,← hμ'] at h1 h2
  let e (i : Fin 5) (x : Ω) := (f x).error A μ R i
  have hem (i) : Integrable (fun x => e i x ^ 2) η ∧
      (∫ x, e i x ^ 2 ∂η) ≤ L / (↑(d-1) : ℝ) := by
    fin_cases i
    · exact ⟨iα,hα⟩
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have hK' : 0 ≤ K := by linarith
  let Z (x : Ω × ℝ × ℝ) := latitudeSample (f x.1).U (f x.1).L (f x.1).B x.2
  let k (v : E) := balancedCap d K (tangentSupport A (p:E) v)
  have hk : Measurable k := by
    have hc' : Continuous (balancedCap d K) := continuous_iff_continuousAt.mpr fun x =>
      (balancedCap_deriv hd K x).continuousAt
    exact hc'.measurable.comp hlip.continuous.measurable
  have iZ : Integrable (fun x => k (Z x)) (η.prod (X.prod Y)) :=
    cap_integrable hd hK' (hlip.continuous.measurable.comp hZ.measurable)
  have hw' : Measurable (fun u : E => ⟪(p:E),g u⟫_ℝ) := measurable_const.inner hb.measurable
  refine ⟨Ω,mΩ,η,prob,fun x => (f x).w,e,z,fun x => ∫ t, k (Z (x,t)) ∂X.prod Y,
    hw'.comp hU.measurable,?_,(sphere_marginal hU hw').trans hw,
    fun i => (hem i).1,fun i => (hem i).2,iZ.integral_prod_left,?_,?_,?_⟩
  · intro x
    exact ⟨le_trans (by linarith : 0 ≤ c) (hb.height _ (hb.mem _)),
      (real_inner_le_norm _ _).trans_eq (by rw [hb.unit,hu _ (hb.mem _),one_mul])⟩
  · exact fun x => integral_nonneg fun t => balancedCap_nonneg hK' _
  · intro x hx'
    rw [← he] at hx'
    apply (f x).target_of_retained hb hf hu hpair hc hε hε' hμ hR hx'.1 hx'.2 hr hr' hC hK hx hy
    apply cap_integrable hd hK'
    apply hlip.continuous.measurable.comp
    apply Continuous.measurable
    unfold latitudeSample latitudeMix
    fun_prop
  · rw [← integral_prod (fun x => k (Z x)) iZ]
    exact le_of_eq (congrArg (fun x : ℝ => x / 2) (sphere_marginal hZ hk))

variable {σ : Measure (Directions E)} [IsProbabilityMeasure σ]

/-- The tangent sampling and moment hypotheses for one axis. The spectral
inequality concerns unit contact fields, before central projection. -/
structure LatitudeMoments (A : Set E) (c : ℝ) (σ : Measure (Directions E))
    (p : Directions E) (ν : Measure (TangentDirections p))
    (X Y : Measure ℝ) (d : ℕ) (L : ℝ) : Prop where
  variance : LatitudeVariance ν d L
  spectral : ∀ (a : TangentDirections p → E) (z : ℝ), Measurable a → (∀ u, a u ∈ A) →
    (∫ u, a u ∂ν) = z • (p : E) →
      c ≤ z^2 + c*(1-z^2) - (0.7071067+c)*(∫ u, ⟪(u : E), a u⟫_ℝ ∂ν)^2
  frames : ∀ (z : ℝ) (g : E → E),
    IsBalancedPole A c (σ.map (fun w : Directions E => -(w : E))) (p : E) z g →
    HasLatitudeFrames ν g X Y d L

/-- Every finite patch either gives the small-mean bound directly or
has the retained-event representation used by the latitude estimate. -/
theorem latitude_patch_alternatives
    (hd : 2 ≤ (d:ℝ)) (hK : 1/2 ≤ K)
    (hf : A.Finite) (hn : A.Nonempty) (hu : ∀ a ∈ A, ‖a‖ = 1)
    (hpair : ∀ a ∈ A, ∀ b ∈ A, c ≤ ⟪a,b⟫_ℝ)
    (hdiam : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ 1+2*r)
    (hc : 0.4999999 ≤ c) (hc' : 1/2-ε ≤ c) (he : ε = retentionTolerance (d-1))
    (hε : 0 ≤ ε) (hε' : ε ≤ 0.00001)
    (hvar : L / (↑(d-1) : ℝ) ≤ 1/10^14)
    (hr : 1/(d:ℝ) ≤ r) (hr' : r ≤ ε) (hC : 1/2 ≤ C)
    (hx : ∀ x : ℝ, |x| ≤ 0.9 → X.real (Icc (x-r) (x+r)) = r)
    (hy : ∀ v : ℝ, |v| ≤ 0.5 → Y.real (Icc (v-r) (v+r)) =
      ∫ t in Icc (v-r) (v+r), C * (1-t^2)^(((d:ℝ)-5)/2))
    {ν : ∀ p : Directions E, Measure (TangentDirections p)} [∀ p, IsProbabilityMeasure (ν p)]
    (hlaw : ∀ p, HasCotangentLaw σ p (ν p) d K)
    (hanti : ∀ p, MeasurePreserving (fun u : TangentDirections p => -(u : E)) (ν p)
      ((ν p).map (fun u : TangentDirections p => (u : E))))
    (hm : ∀ p, LatitudeMoments A c σ p (ν p) X Y d L)
    (hsmall : ∀ (Ω : Type) [MeasurableSpace Ω] (η : Measure Ω)
      [IsProbabilityMeasure η] (K : ℝ) (h : Ω → ℝ),
      1/2 ≤ K → (∀ x, 0 ≤ h x) → Integrable h η →
      Integrable (fun x => balancedCap d K (h x)) η →
      (∫ x, h x ∂η) ≤ 0.635 →
      (1.18468 ^ d)⁻¹ ≤ ∫ x, balancedCap d K (h x) ∂η) :
    (1.18468 ^ d)⁻¹ / 2 ≤ σ.real (positivePolar A) ∨
    RetainedPolarInput (d-1) L (LatitudeTarget d (400*ε)) (σ.real (positivePolar A)) := by
  have hd' := one_lt_two.trans_le hd
  have hc₀ : 0 < c := by linarith
  have hK₀ : 0 ≤ K := by linarith
  obtain ⟨b,z,g,hb⟩ := balanced_pole hf hn hu hc₀ hpair (meridian_hyperplane_null hd' hK₀ hlaw)
  let P : Directions E := ⟨b,hb.unit⟩
  have hpos (a) (ha : a ∈ A) : 0 < ⟪(P:E),a⟫_ℝ := hc₀.trans_le (hb.height _ ha)
  rw [polar_integral hd' hK₀ (hlaw P) hf.isCompact hn hpos]
  let a (u : TangentDirections P) := g (u : E)
  let h := polarSlope A P
  let w (u : TangentDirections P) := ⟪(P:E),a u⟫_ℝ
  let μ := ∫ u, h u ∂ν P
  have heq (u : TangentDirections P) : h u = ⟪(u:E),a u⟫_ℝ / w u := by
    have hg : IsGreatest (slopeAt (P:E) (u:E) '' A) (slopeAt (P:E) (u:E) (a u)) :=
      ⟨⟨_,hb.mem _,rfl⟩,by rintro _ ⟨x,hx',rfl⟩; exact hb.maximal _ _ hx'⟩
    exact hg.csSup_eq
  have hl : LipschitzWith 3 (tangentSupport A (P:E)) :=
    support_lipschitz hf hn hu (b := fun x => ⟪(P:E),x⟫_ℝ)
      (fun x hx' => le_trans (by linarith : 1/3 ≤ c) (hb.height _ hx'))
  rcases le_total μ 0.635 with hlo | hlo
  · left
    have hn' (u) : 0 ≤ h u := by rw [heq]; exact hb.nonneg _ u.property.2
    exact div_le_div_of_nonneg_right (hsmall _ (ν P) K h hK hn' (tangent_integrable hl.continuous)
      (integrable_polar_cap hd' hK₀ hf.isCompact hn hpos) hlo) (by norm_num)
  right
  have ma : Measurable a := hb.measurable.comp measurable_subtype_coe
  have ha (u) : a u ∈ A := hb.mem _
  have hmean := hb.tangent_mean (p := P) hc₀ hd' hK₀ (hlaw P)
  have ia : Integrable a (ν P) := Integrable.of_bound ma.aestronglyMeasurable 1
    (Eventually.of_forall fun u => (hu _ (ha u)).le)
  have iw : Integrable w (ν P) := ia.const_inner (𝕜 := ℝ) (P:E)
  have hw : (∫ u, w u ∂ν P) = z := by
    change (∫ u, ⟪(P:E),a u⟫_ℝ ∂ν P) = z
    change (∫ u, a u ∂ν P) = z • (P:E) at hmean
    rw [integral_inner ia,hmean,real_inner_smul_self_right,P.property,one_mul,mul_one]
  have hw' (u) : w u ∈ Icc (0:ℝ) 1 :=
    ⟨(hpos _ (ha u)).le,(real_inner_le_norm _ _).trans_eq (by rw [P.property,hu _ (ha u),one_mul])⟩
  have hdot (u : TangentDirections P) : ⟪(u:E),a u⟫_ℝ = w u * h u := by
    rw [heq,mul_div_cancel₀ _ (hpos _ (ha u)).ne']
  have im : Integrable (fun u => w u * h u) (ν P) := by
    simp_rw [← hdot]
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun u => ?_)
    simpa only [u.property.1,hu _ (ha u),one_mul] using norm_inner_le_norm (𝕜 := ℝ) (u:E) (a u)
  have hspec := (hm P).spectral a z ma ha hmean
  simp_rw [hdot] at hspec
  have hz : 0.7 ≤ z := le_trans ((Real.le_sqrt (by norm_num) hc₀.le).mpr (by linarith)) hb.lower
  have iv : Integrable (fun u => (h u-μ)^2) (ν P) :=
    tangent_integrable (k := fun v => (tangentSupport A (P:E) v - μ)^2)
      ((hl.continuous.sub continuous_const).pow 2)
  have hh := latitude_mean hc (le_refl 0.7071067) hz hw' iw hw im iv
    (((hm P).variance _ hl (projected_selector (p := P) hb hf hu (by linarith))).trans hvar) hspec
  have hl' : LipschitzWith 3 (rawSupport A) := by
    simpa only [div_one] using! support_lipschitz hf hn hu (b := fun _ => 1)
      (by intros; norm_num)
  have hR : (∫ u, rawSupport A (u:E) ∂ν P) ≤ 1/2+r := by
    refine raw_mean_of_symmetry (tangent_integrable hl'.continuous)
      (tangent_integrable (hl'.continuous.comp continuous_neg))
      (sphere_marginal (hanti P) hl'.continuous.measurable).symm ?_
    exact fun u => raw_diameter hn hdiam _ u.property.1
  exact retained_of_marginals hd hK hb hf hu hpair he hc' hε hε' ⟨hlo,hh⟩
    (hR.trans (by linarith)) hw hl hl' (hm P).variance hr hr' hC hx hy ((hm P).frames z g hb)

end BorsukParity
