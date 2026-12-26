module

public import BorsukFormal.Brouwer
public import BorsukParity.PolarIntegral
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! A balanced pole for a finite contact set in §14. Maximizers are
chosen using one fixed random ambient vector for every candidate pole.
This avoids identifying the different tangent spheres. -/

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace BorsukParity

/-- At an input where the scores are distinct, every choice of a maximizing
contact is locally constant. This applies to either argument of a score. -/
private theorem continuousAt_maximizer {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] {A : Set E} (hA : A.Finite) {s : X → E → ℝ}
    (hs : ∀ a ∈ A, Continuous (fun x => s x a)) {g : X → E}
    (hg : ∀ x, g x ∈ A) (hmax : ∀ x, ∀ a ∈ A, s x a ≤ s x (g x))
    {x : X} (hinj : InjOn (s x) A) : ContinuousAt g x := by
  have hwin : ∀ᶠ y in 𝓝 x, ∀ a ∈ A, a ≠ g x → s y a < s y (g x) := by
    refine hA.eventually_all.mpr fun a ha => ?_
    by_cases he : a = g x
    · exact Eventually.of_forall fun _ h => (h he).elim
    have hlt := (hmax x a ha).lt_of_ne (fun h => he (hinj ha (hg x) h))
    exact ((hs a ha).continuousAt.tendsto.eventually_lt
      (hs _ (hg x)).continuousAt.tendsto hlt).mono fun _ h _ => h
  apply (continuousAt_const (y := g x)).congr_of_eventuallyEq
  filter_upwards [hwin] with y hy
  exact by_contra fun hn => (hy (g y) (hg y) hn).not_ge (hmax y _ (hg x))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

private theorem measurable_of_ae_continuousAt {g : E → E}
    (h : ∀ᵐ u ∂μ, ContinuousAt g u) : AEStronglyMeasurable g μ := by
  let S := {u | ContinuousAt g u}
  have hs : ContinuousOn g S := fun _ hu => ContinuousAt.continuousWithinAt hu
  have hn : NullMeasurableSet S μ := by
    have h0 : μ Sᶜ = 0 := ae_iff.mp h
    simpa using (NullMeasurableSet.of_null h0).compl
  have hm := hs.aemeasurable₀ hn
  rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ u ∂μ, u ∈ S from h)] at hm
  exact hm.aestronglyMeasurable

/-- Every absolutely continuous input law gives linear hyperplanes
measure zero. In particular this applies to a nondegenerate Gaussian. -/
theorem no_hyperplane_mass_of_ac {ν : Measure E} [ν.IsAddHaarMeasure] (hac : μ ≪ ν)
    (v : E) (hv : v ≠ 0) : ∀ᵐ u ∂μ, ⟪v, u⟫_ℝ ≠ 0 := by
  let L := innerₗ E v
  have hker : L.ker ≠ ⊤ := by
    intro he
    have h : v ∈ L.ker := he.symm ▸ Submodule.mem_top
    have hh : ⟪v, v⟫_ℝ = 0 := h
    exact hv (inner_self_eq_zero.mp hh)
  rw [ae_iff]
  simp only [not_not]
  exact hac (Measure.addHaar_submodule ν L.ker hker)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Distinct positive rescalings of unit contacts give distinct linear
scores outside a finite union of hyperplanes. -/
theorem pole_scores_distinct {A : Set E} (hA : A.Finite) (hunit : ∀ a ∈ A, ‖a‖ = 1)
    (hμ : ∀ v : E, v ≠ 0 → ∀ᵐ u ∂μ, ⟪v, u⟫_ℝ ≠ 0)
    {x : E} (hpos : ∀ a ∈ A, 0 < ⟪x, a⟫_ℝ) :
    ∀ᵐ u ∂μ, InjOn (fun a => ⟪u, a⟫_ℝ / ⟪x, a⟫_ℝ) A := by
  have h : ∀ᵐ u ∂μ, ∀ a ∈ A, ∀ b ∈ A, ⟪u, a⟫_ℝ / ⟪x, a⟫_ℝ = ⟪u, b⟫_ℝ / ⟪x, b⟫_ℝ → a = b := by
    refine hA.eventually_all.mpr fun a ha => hA.eventually_all.mpr fun b hb => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ _ => hab
    have hne : ⟪x, b⟫_ℝ • a - ⟪x, a⟫_ℝ • b ≠ 0 := by
      intro he
      have hev := sub_eq_zero.mp he
      have heq := congrArg norm hev
      rw [norm_smul, norm_smul, hunit a ha, hunit b hb, mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (hpos b hb), abs_of_pos (hpos a ha)] at heq
      rw [heq] at hev
      exact hab (smul_right_injective E (hpos a ha).ne' hev)
    filter_upwards [hμ _ hne] with u hu he
    rw [div_eq_div_iff (hpos a ha).ne' (hpos b hb).ne'] at he
    exact (hu (by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm u a, real_inner_comm u b]
      linarith only [he])).elim
  exact h.mono fun u hu a ha b hb => hu a ha b hb

variable [IsProbabilityMeasure μ]

/-- Integrability of the chosen contact and continuity of its mean,
with a separate null exceptional set for each parameter. -/
theorem continuous_maximizer_average {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {A : Set E} (hA : A.Finite) (hunit : ∀ a ∈ A, ‖a‖ = 1) {s : X → E → E → ℝ}
    (hs : ∀ x, ∀ a ∈ A, Continuous (fun u => s x u a))
    (hs' : ∀ u, ∀ a ∈ A, Continuous (fun x => s x u a))
    {g : X → E → E} (hg : ∀ x u, g x u ∈ A)
    (hmax : ∀ x u, ∀ a ∈ A, s x u a ≤ s x u (g x u))
    (hinj : ∀ x, ∀ᵐ u ∂μ, InjOn (s x u) A) :
    (∀ x, Integrable (g x) μ) ∧ Continuous (fun x => ∫ u, g x u ∂μ) := by
  have hm (x) : AEStronglyMeasurable (g x) μ :=
    measurable_of_ae_continuousAt ((hinj x).mono fun _ h =>
      continuousAt_maximizer hA (hs x) (hg x) (hmax x) h)
  have hb (x) : ∀ᵐ u ∂μ, ‖g x u‖ ≤ 1 := Eventually.of_forall fun u => (hunit _ (hg x u)).le
  refine ⟨fun x => (integrable_const (1 : ℝ)).mono' (hm x) (hb x), continuous_iff_continuousAt.mpr ?_⟩
  intro x
  apply continuousAt_of_dominated (Eventually.of_forall hm)
    (Eventually.of_forall hb) (integrable_const _)
  exact (hinj x).mono fun u hu => continuousAt_maximizer hA (hs' u)
    (fun y => hg y u) (fun y => hmax y u) hu

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Choose a measurable maximizer, resolving ties by a fixed order.
The last assertion lets us change the input by any transformation
preserving the score ordering, including the passage to a meridian. -/
private theorem choose_maximizer {X : Type*} [MeasurableSpace X] {A : Set E}
    (hA : A.Finite) (hne : A.Nonempty) (s : X → E → ℝ)
    (hs : ∀ g : X → E, Measurable g → Measurable (fun x => s x (g x))) :
    ∃ g : X → E, Measurable g ∧ (∀ x, g x ∈ A) ∧
      (∀ x, ∀ a ∈ A, s x a ≤ s x (g x)) ∧
      ∀ x y, (∀ a ∈ A, ∀ b ∈ A, s x a ≤ s x b ↔ s y a ≤ s y b) → g x = g y := by
  classical
  induction A, hA using Set.Finite.induction_on with
  | empty => exact (not_nonempty_empty hne).elim
  | @insert a A _ _ ih =>
    rcases A.eq_empty_or_nonempty with rfl | hn
    · exact ⟨fun _ => a, measurable_const, by simp, by simp, fun _ _ _ => rfl⟩
    obtain ⟨g, hm, hg, hmax, he⟩ := ih hn
    let U := {x | s x (g x) ≤ s x a}
    have hu : MeasurableSet U := measurableSet_le (hs g hm) (hs _ measurable_const)
    let f := U.piecewise (fun _ => a) g
    refine ⟨f, Measurable.piecewise hu measurable_const hm, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ U
      · simp [f, hx]
      · simp [f, hx, hg x]
    · intro x b hb
      by_cases hx : x ∈ U
      · simp only [f, piecewise_eq_of_mem U _ _ hx]
        rcases hb with rfl | hb
        · exact le_rfl
        · exact (hmax x b hb).trans hx
      · simp only [f, piecewise_eq_of_notMem U _ _ hx]
        rcases hb with rfl | hb
        · exact (not_le.mp hx).le
        · exact hmax x b hb
    · intro x y h
      have hxy := he x y (fun b hb c hc => h b (Or.inr hb) c (Or.inr hc))
      have huv : x ∈ U ↔ y ∈ U := by
        change s x (g x) ≤ s x a ↔ s y (g y) ≤ s y a
        rw [h _ (Or.inr (hg x)) a (Or.inl rfl), hxy]
      by_cases hx : x ∈ U
      · simp [f, hx, huv.mp hx]
      · simp [f, hx, mt huv.mpr hx, hxy]

/-- The unscaled maximizing contacts have mean z p and all lie at
height at least c. The last condition records consistent tie-breaking. -/
structure IsBalancedPole (A : Set E) (c : ℝ) (μ : Measure E) (p : E) (z : ℝ)
    (g : E → E) : Prop where
  unit : ‖p‖ = 1
  lower : Real.sqrt c ≤ z
  upper : z ≤ 1
  hull : z • p ∈ convexHull ℝ A
  height : ∀ a ∈ A, c ≤ ⟪p, a⟫_ℝ
  mem : ∀ u, g u ∈ A
  maximal : ∀ u, ∀ a ∈ A, ⟪u, a⟫_ℝ / ⟪p, a⟫_ℝ ≤ ⟪u, g u⟫_ℝ / ⟪p, g u⟫_ℝ
  nonneg : ∀ u, ⟪p, u⟫_ℝ = 0 → 0 ≤ ⟪u, g u⟫_ℝ / ⟪p, g u⟫_ℝ
  measurable : Measurable g
  integrable : Integrable g μ
  mean : (∫ u, g u ∂μ) = z • p
  mean_height : (∫ u, ⟪p, g u⟫_ℝ ∂μ) = z
  consistent : ∀ u v, (∀ a ∈ A, ∀ b ∈ A, ⟪u, a⟫_ℝ / ⟪p, a⟫_ℝ ≤ ⟪u, b⟫_ℝ / ⟪p, b⟫_ℝ ↔
    ⟪v, a⟫_ℝ / ⟪p, a⟫_ℝ ≤ ⟪v, b⟫_ℝ / ⟪p, b⟫_ℝ) → g u = g v

/-- Brouwer on the convex hull itself, using ambient scores before
normalizing the pole. The only distributional hypothesis is that no
linear hyperplane carries positive mass. -/
theorem balanced_pole {A : Set E} (hA : A.Finite) (hne : A.Nonempty)
    (hunit : ∀ a ∈ A, ‖a‖ = 1) {c : ℝ} (hc : 0 < c)
    (hpair : ∀ a ∈ A, ∀ b ∈ A, c ≤ ⟪a, b⟫_ℝ)
    (hμ : ∀ v : E, v ≠ 0 → ∀ᵐ u ∂μ, ⟪v, u⟫_ℝ ≠ 0) :
    ∃ (p : E) (z : ℝ) (g : E → E), IsBalancedPole A c μ p z g := by
  let H := convexHull ℝ A
  have hH := hA.isCompact_convexHull ℝ
  have ha (x : H) (a : E) (ha : a ∈ A) : c ≤ ⟪(x : E), a⟫_ℝ := by
    rw [real_inner_comm]
    exact convexHull_min (show A ⊆ {b | c ≤ innerₗ E a b} from fun b hb => hpair a ha b hb)
      (convex_halfSpace_ge (innerₗ E a).isLinear c) x.property
  have hp (x : H) (a : E) (ha' : a ∈ A) := hc.trans_le (ha x a ha')
  let s (x : H) (u a : E) := ⟪u, a⟫_ℝ / ⟪(x : E), a⟫_ℝ
  have hs (x : H) (g : E → E) (hg : Measurable g) : Measurable fun u => s x u (g u) :=
    (measurable_id.inner hg).div (measurable_const.inner hg)
  choose g hm hg hmax he using fun x : H => choose_maximizer hA hne (s x) (hs x)
  have h₁ (x : H) (a : E) (_ : a ∈ A) : Continuous (fun u => s x u a) :=
    (continuous_id.inner continuous_const).div_const _
  have h₂ (u a : E) (ha' : a ∈ A) : Continuous (fun x => s x u a) :=
    continuous_const.div (continuous_subtype_val.inner continuous_const) (fun x => (hp x a ha').ne')
  obtain ⟨hi, hcont⟩ := continuous_maximizer_average hA hunit h₁ h₂ hg hmax
    (fun x => pole_scores_distinct hA hunit hμ (hp x))
  have hmem (x : H) : (∫ u, g x u ∂μ) ∈ H :=
    (convex_convexHull ℝ A).integral_mem hH.isClosed
      (Eventually.of_forall fun u => subset_convexHull ℝ A (hg x u)) (hi x)
  let F : C(H, H) := ⟨fun x => ⟨_, hmem x⟩, hcont.subtype_mk hmem⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point H (convex_convexHull ℝ A) hH
    (hne.mono (subset_convexHull ℝ A)) F
  have heq : (∫ u, g x u ∂μ) = (x : E) := congrArg Subtype.val hx
  have hlo : Real.sqrt c ≤ ‖(x : E)‖ := by
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    rw [← real_inner_self_eq_norm_sq]
    exact convexHull_min (show A ⊆ {b | c ≤ innerₗ E (x : E) b} from fun b hb => ha x b hb)
      (convex_halfSpace_ge (innerₗ E (x : E)).isLinear c) x.property
  have hup : ‖(x : E)‖ ≤ 1 := by
    have hball : A ⊆ Metric.closedBall (0 : E) 1 := by
      intro a ha'
      rw [Metric.mem_closedBall, dist_zero_right, hunit a ha']
    simpa [Metric.mem_closedBall, dist_zero_right] using
      convexHull_min hball (convex_closedBall _ _) x.property
  let z := ‖(x : E)‖
  have hz : 0 < z := (Real.sqrt_pos.mpr hc).trans_le hlo
  let p : E := z⁻¹ • (x : E)
  have hpu : ‖p‖ = 1 := by
    unfold p
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz)]
    exact inv_mul_cancel₀ hz.ne'
  have hxp : z • p = (x : E) := smul_inv_smul₀ hz.ne' _
  have hheight (a) (ha' : a ∈ A) : c ≤ ⟪p, a⟫_ℝ := by
    have h := ha x a ha'
    rw [← hxp, real_inner_smul_left] at h
    exact h.trans (mul_le_of_le_one_left
      (nonneg_of_mul_nonneg_right (hc.le.trans h) hz) hup)
  have hscore (u a b : E) :
      s x u a ≤ s x u b ↔ ⟪u, a⟫_ℝ / ⟪p, a⟫_ℝ ≤ ⟪u, b⟫_ℝ / ⟪p, b⟫_ℝ := by
    unfold s
    rw [← hxp, real_inner_smul_left p a z, real_inner_smul_left p b z,
      mul_comm z, mul_comm z,
      ← div_div, ← div_div, div_le_div_iff_of_pos_right hz]
  have hm' (u a : E) (ha' : a ∈ A) := (hscore u a _).mp (hmax x u a ha')
  refine ⟨p, z, g x, hpu, hlo, hup, hxp.symm ▸ x.property, hheight, hg x, hm', ?_,
    hm x, hi x, heq.trans hxp.symm, ?_, ?_⟩
  · intro u hu
    by_contra! hneg
    have hsub : A ⊆ {a | innerₗ E u a < 0} := by
      intro a ha'
      have ht := (div_lt_iff₀ (hc.trans_le (hheight a ha'))).mp ((hm' u a ha').trans_lt hneg)
      rwa [zero_mul] at ht
    have hlt : ⟪u, (x : E)⟫_ℝ < 0 :=
      convexHull_min hsub (convex_halfSpace_lt (innerₗ E u).isLinear 0) x.property
    rw [← hxp, real_inner_smul_right, real_inner_comm, hu, mul_zero] at hlt
    exact lt_irrefl _ hlt
  · rw [integral_inner (hi x), heq, ← hxp, real_inner_smul_self_right, hpu, mul_one, mul_one]
  · intro u v h
    exact he x u v (fun a ha' b hb =>
      (hscore u a b).trans ((h a ha' b hb).trans (hscore v a b).symm))

section Meridian

variable {σ : Measure (Directions E)} [IsProbabilityMeasure σ] {d K : ℝ}

omit [FiniteDimensional ℝ E] in
/-- A meridian marginal of a probability law has total mass one. -/
private theorem cotangent_probability (hd : 1 < d) (hK : 0 ≤ K) {p : Directions E}
    {ν : Measure (TangentDirections p)} [IsProbabilityMeasure ν]
    (hlaw : HasCotangentLaw σ p ν d K) : IsProbabilityMeasure (cotangentLaw d K) := by
  let : IsFiniteMeasure (cotangentLaw d K) := finite_cotangentLaw hd hK
  have h : σ univ = 1 := measure_univ
  rw [← hlaw, Measure.map_apply (continuous_meridian p).measurable MeasurableSet.univ,
    preimage_univ, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul] at h
  exact ⟨h⟩

omit [FiniteDimensional ℝ E] in
/-- The negative ambient vector has the desired orientation for the
meridian convention of §14. At the pole parallel to v the exceptional
hyperplane is precisely the zero cotangent section. -/
theorem meridian_hyperplane_null (hd : 1 < d) (hK : 0 ≤ K)
    {ν : ∀ p : Directions E, Measure (TangentDirections p)} [∀ p, IsProbabilityMeasure (ν p)]
    (hlaw : ∀ p, HasCotangentLaw σ p (ν p) d K)
    (v : E) (hv : v ≠ 0) :
    ∀ᵐ u ∂σ.map (fun w : Directions E => -(w : E)), ⟪v, u⟫_ℝ ≠ 0 := by
  let p : Directions E := ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv⟩
  let : IsProbabilityMeasure (cotangentLaw d K) := cotangent_probability hd hK (hlaw p)
  let N := {u : E | ⟪v, u⟫_ℝ = 0}
  have hn : MeasurableSet N :=
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
  have he : meridian p ⁻¹' ((fun w : Directions E => -(w : E)) ⁻¹' N) ⊆ univ ×ˢ {0} := by
    rintro ⟨u, t⟩ ht
    change ⟪v, -((Real.sqrt (1+t^2))⁻¹ • (t • (p : E) - (u : E)))⟫_ℝ = 0 at ht
    have hve : v = ‖v‖ • (p : E) := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _).symm
    rw [hve, inner_neg_right, neg_eq_zero, real_inner_smul_left, real_inner_smul_right,
      inner_sub_right, u.property.2, sub_zero, real_inner_smul_self_right,
      p.property, mul_one, mul_one] at ht
    exact ⟨mem_univ _, (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left
      (norm_ne_zero_iff.mpr hv))).resolve_left (by positivity)⟩
  rw [ae_iff]
  simp only [not_not]
  change (σ.map (fun w : Directions E => -(w : E))) N = 0
  have hneg : Measurable (fun w : Directions E => -(w : E)) := measurable_subtype_coe.neg
  rw [Measure.map_apply hneg hn, ← hlaw p,
    Measure.map_apply (continuous_meridian p).measurable (hn.preimage hneg)]
  apply measure_mono_null he
  have hzero : cotangentLaw d K {0} = 0 := by unfold cotangentLaw; exact measure_singleton _
  rw [Measure.prod_prod, hzero, mul_zero]

theorem IsBalancedPole.tangent_mean {p : Directions E} {A : Set E} {c z : ℝ} {g : E → E}
    (hb : IsBalancedPole A c (σ.map (fun w : Directions E => -(w : E))) (p : E) z g)
    (hc : 0 < c) (hd : 1 < d) (hK : 0 ≤ K)
    {ν : Measure (TangentDirections p)} [IsProbabilityMeasure ν]
    (hlaw : HasCotangentLaw σ p ν d K) :
    (∫ u : TangentDirections p, g (u : E) ∂ν) = z • (p : E) := by
  let : IsProbabilityMeasure (cotangentLaw d K) := cotangent_probability hd hK hlaw
  have he (u : TangentDirections p) (t : ℝ) : g (-(meridian p (u,t) : E)) = g (u : E) := by
    have H (a : E) (ha : a ∈ A) :
        ⟪-(meridian p (u,t) : E), a⟫_ℝ / ⟪(p : E), a⟫_ℝ =
          (Real.sqrt (1+t^2))⁻¹ * (⟪(u : E), a⟫_ℝ / ⟪(p : E), a⟫_ℝ - t) := by
      have hpos := hc.trans_le (hb.height a ha)
      change ⟪-((Real.sqrt (1+t^2))⁻¹ • (t • (p : E) - (u : E))), a⟫_ℝ / _ = _
      rw [inner_neg_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left]
      field_simp
      ring
    apply hb.consistent
    intro a ha b hb'
    rw [H a ha, H b hb', mul_le_mul_iff_of_pos_left (by positivity), sub_le_sub_iff_right]
  have hm := hb.mean
  have hneg : Measurable (fun w : Directions E => -(w : E)) := measurable_subtype_coe.neg
  have hgn : Measurable (fun w : Directions E => g (-(w : E))) := hb.measurable.comp hneg
  rw [integral_map hneg.aemeasurable hb.measurable.aestronglyMeasurable,
    ← hlaw, integral_map (continuous_meridian p).measurable.aemeasurable
      hgn.aestronglyMeasurable] at hm
  calc
    _ = ∫ u : TangentDirections p, g (u : E) ∂((ν.prod (cotangentLaw d K)).map Prod.fst) := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    _ = ∫ w, g (-(meridian p w : E)) ∂(ν.prod (cotangentLaw d K)) := by
      rw [integral_map measurable_fst.aemeasurable
        (show Measurable (fun u : TangentDirections p => g (u : E)) from
          hb.measurable.comp measurable_subtype_coe).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun w => (he w.1 w.2).symm)
    _ = _ := hm

/-- For finite contacts the remaining inputs are the spherical sampling
law and the spectral moment estimate for unit contact fields. No pole
or maximizing selector is assumed. -/
theorem balanced_finite_polar {A : Set E} {q c t : ℝ}
    (hA : A.Finite) (hne : A.Nonempty) (hunit : ∀ a ∈ A, ‖a‖ = 1)
    (hc : 0 < c) (hc' : c ≤ 1) (ht : 0 < t+c)
    (hpair : ∀ a ∈ A, ∀ b ∈ A, c ≤ ⟪a, b⟫_ℝ)
    (hq : 0 < q) (hq' : ∀ x ∈ convexHull ℝ A, q ≤ ‖x‖)
    (hd : 2 ≤ d) (hK : 0 ≤ K)
    {ν : ∀ p : Directions E, Measure (TangentDirections p)} [∀ p, IsProbabilityMeasure (ν p)]
    (hlaw : ∀ p, HasCotangentLaw σ p (ν p) d K)
    (hspec : ∀ (p : Directions E) (a : TangentDirections p → E) (z : ℝ),
      Measurable a → (∀ u, a u ∈ A) → (∫ u, a u ∂ν p) = z • (p : E) →
        c ≤ z^2 + c*(1-z^2) - (t+c)*(∫ u, ⟪(u : E), a u⟫_ℝ ∂ν p)^2) :
    q / (2 * Real.sqrt ((t+c)/(1+t))) * balancedCap d K (Real.sqrt ((1-c)/(t+c))) ≤
      σ.real (positivePolar A) := by
  have hd' := one_lt_two.trans_le hd
  obtain ⟨p, z, g, hb⟩ := balanced_pole hA hne hunit hc hpair
    (meridian_hyperplane_null hd' hK hlaw)
  let P : Directions E := ⟨p, hb.unit⟩
  have hm := hb.tangent_mean (p := P) hc hd' hK (hlaw P)
  have hz : q ≤ z := by
    have h := hq' _ hb.hull
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((Real.sqrt_nonneg c).trans hb.lower),
      hb.unit, mul_one] at h
  let a (u : TangentDirections P) := g (u : E)
  have ma : Measurable a := hb.measurable.comp measurable_subtype_coe
  have ha (u) : a u ∈ A := hb.mem _
  exact balanced_polar_measure hd hK (hlaw P) hc' ht hq hz hA.isCompact hne hunit
    (fun b h => hc.trans_le (hb.height b h)) a ha ma (fun u => hb.maximal (u : E))
    hm (hspec P a z ma ha hm)

end Meridian

end BorsukParity
