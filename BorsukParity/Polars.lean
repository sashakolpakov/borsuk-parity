module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp

/-!
# From support moments to the polar probability

The probability spaces below can be the two tangent spheres, or their
equal mixture. The coupling estimate, the width bound and the polar
integration formula are inputs. The elimination of the unknown contact
heights, the antipodal minimization and the expectation bounds are proved here.
-/

@[expose] public section

open MeasureTheory Set

namespace BorsukParity

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Central projection onto the tangent plane. A projected support value
divided by its scale is the original transverse product. -/
theorem polar_support_height {p a u : E} {q : ℝ} (hp : ‖p‖ = 1) (ha : ‖a‖ = 1)
    (hq : 0 < q) (hheight : q ≤ ⟪a, p⟫_ℝ) (hu : ⟪u, p⟫_ℝ = 0) :
    let s := q / ⟪a, p⟫_ℝ
    let v := s • a - q • p
    q ≤ s ∧ s ≤ 1 ∧ ⟪v, p⟫_ℝ = 0 ∧ ⟪u, v⟫_ℝ / s = ⟪u, a⟫_ℝ := by
  have hpos := hq.trans_le hheight
  have hupper := real_inner_le_norm a p
  rw [ha, hp, one_mul] at hupper
  dsimp
  refine ⟨(le_div_iff₀ hpos).mpr ?_, (div_le_one hpos).mpr hheight, ?_, ?_⟩
  · simpa using mul_le_mul_of_nonneg_left hupper hq.le
  · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq p, hp, div_mul_cancel₀ _ hpos.ne']
    ring
  · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hu, mul_zero, sub_zero, mul_div_cancel_left₀ _ (div_pos hq hpos).ne']

/-- The scaled products in the spectral estimate are those of the
transverse vectors `s • a - q • p`. -/
theorem polar_scaled_inner {p a b : E} {s r q : ℝ} (hp : ‖p‖ = 1)
    (ha : s * ⟪a, p⟫_ℝ = q) (hb : r * ⟪b, p⟫_ℝ = q) :
    ⟪s • a - q • p, r • b - q • p⟫_ℝ = s * r * ⟪a, b⟫_ℝ - q ^ 2 := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq p, hp]
  rw [real_inner_comm b p]
  linarith only [congrArg (fun x => q * x) ha, congrArg (fun x => q * x) hb]

/-- The pointwise loss in the height variable, including zero support.
Here the parameters of the paper are `A = 2cα` and `B = Rx`. -/
theorem polar_height_loss {A B w : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : 0 ≤ w) (hw' : w < 1) :
    -(max (Real.sqrt A - Real.sqrt B) 0) ^ 2 ≤ B * w / (1 - w) - A * w := by
  rw [le_sub_iff_add_le, le_div_iff₀ (sub_pos.mpr hw')]
  rcases le_total A B with h | h
  · rw [max_eq_right (sub_nonpos.mpr (Real.sqrt_le_sqrt h))]
    linarith only [mul_le_mul_of_nonneg_right h hw, mul_nonneg hA (sq_nonneg w)]
  · rw [max_eq_left (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
    have hs := sq_nonneg (Real.sqrt A * (1 - w) - Real.sqrt B)
    have ha := Real.sq_sqrt hA
    have hb := Real.sq_sqrt hB
    linarith only [hs, ha, hb, congrArg (fun t => t * w) ha,
      congrArg (fun t => t * w ^ 2) ha, congrArg (fun t => t * w) hb]

/-- The loss estimate is sharp, as an infimum even when `B = 0`. -/
theorem polar_height_inf {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    IsGLB ((fun w => B * w / (1 - w) - A * w) '' Ico (0 : ℝ) 1)
      (-(max (Real.sqrt A - Real.sqrt B) 0) ^ 2) := by
  constructor
  · rintro _ ⟨w, hw, rfl⟩
    exact polar_height_loss hA hB hw.1 hw.2
  · intro z hz
    have low (w : ℝ) (hw : 0 ≤ w) (hw' : w < 1) :
        z ≤ B * w / (1 - w) - A * w := hz ⟨w, ⟨hw, hw'⟩, rfl⟩
    have hz0 : z ≤ 0 := by simpa using low 0 le_rfl zero_lt_one
    rcases le_total A B with h | h
    · rw [max_eq_right (sub_nonpos.mpr (Real.sqrt_le_sqrt h))]
      simpa using hz0
    rw [max_eq_left (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
    rcases eq_or_lt_of_le hB with hb | hb
    · subst B
      simp only [Real.sqrt_zero, sub_zero, Real.sq_sqrt hA]
      by_contra! hza
      have ha : 0 < A := by linarith only [hz0, hza]
      have hw : 0 ≤ (A - z) / (2 * A) :=
        div_nonneg (sub_nonneg.mpr (hz0.trans hA)) (mul_nonneg zero_le_two hA)
      have hw' : (A - z) / (2 * A) < 1 := by
        rw [div_lt_iff₀ (mul_pos zero_lt_two ha)]
        linarith only [hza]
      have hl := low _ hw hw'
      simp only [zero_mul, zero_div, zero_sub] at hl
      rw [← mul_div_assoc] at hl
      have hmul := (div_le_iff₀ (mul_pos zero_lt_two ha)).mp (by
        simpa only [neg_neg] using neg_le_neg hl : A * (A - z) / (2 * A) ≤ -z)
      linarith only [hmul, mul_lt_mul_of_pos_right hza ha]
    · have ha := Real.sqrt_pos.mpr (hb.trans_le h)
      have hs := Real.sqrt_pos.mpr hb
      have hw := sub_nonneg.mpr ((div_le_one ha).mpr (Real.sqrt_le_sqrt h))
      have hl := low _ hw (sub_lt_self _ (div_pos hs ha))
      refine hl.trans (le_of_eq ?_)
      rw [sub_sub_cancel]
      have eq : B * (1 - Real.sqrt B / Real.sqrt A) / (Real.sqrt B / Real.sqrt A) =
          Real.sqrt B * (Real.sqrt A - Real.sqrt B) := by
        apply (div_eq_iff (div_pos hs ha).ne').mpr
        conv_lhs => lhs; rw [← Real.sq_sqrt hB]
        field_simp
      rw [eq]
      conv_lhs => rhs; lhs; rw [← Real.sq_sqrt hA]
      field_simp
      ring

/-- The function minimized over antipodal pairs of support values. -/
noncomputable def polarZ (F : ℝ → ℝ) (m c t H α R x : ℝ) : ℝ :=
  F x - α * m * (x - H) ^ 2 + (R + 2 * α * t * H) * (x - H) -
    (max (Real.sqrt (2 * c * α) - Real.sqrt (R * x)) 0) ^ 2

/-- A continuous cap function gives an attained minimum on the full
triangle. The expectation theorem also accepts any certified lower bound. -/
theorem polar_triangle_min {F : ℝ → ℝ} (hF : Continuous F)
    (m c t H α R : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    let Z := polarZ F m c t H α R
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 2 * M ∧
      ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v ≤ 2 * M →
        (Z x + Z y) / 2 ≤ (Z u + Z v) / 2 := by
  let Z := polarZ F m c t H α R
  let S := (Icc 0 (2 * M) ×ˢ Icc 0 (2 * M)) ∩
    {p : ℝ × ℝ | p.1 + p.2 ≤ 2 * M}
  have hc : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  have mem {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 2 * M) : (x, y) ∈ S :=
    ⟨⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩, h⟩
  have hZ : Continuous Z := by unfold Z polarZ; fun_prop
  have hf : Continuous (fun p : ℝ × ℝ => (Z p.1 + Z p.2) / 2) := by fun_prop
  obtain ⟨p, hp, hp'⟩ := hc.exists_isMinOn
    ⟨(0, 0), mem le_rfl le_rfl (by linarith)⟩ hf.continuousOn
  exact ⟨p.1, p.2, hp.1.1.1, hp.1.2.1, hp.2, fun _ _ hu hv h => hp' (mem hu hv h)⟩

/-- Writing the upper estimate for `Z` in powers of the support makes the
moment assumptions and the two cancellations explicit. -/
private theorem polar_majorant {F : ℝ → ℝ} {m c t H α R x w : ℝ}
    (hc : 0 ≤ c) (hα : 0 ≤ α) (hR : 0 ≤ R) (hx : 0 ≤ x)
    (hw : 0 ≤ w) (hw' : w < 1) :
    polarZ F m c t H α R x + (α * (m + 2 * t) * H ^ 2 + R * H) ≤
      F x - α * m * x ^ 2 + (2 * α * (m + t) * H) * x + R * (x / (1 - w)) - 2 * c * α * w := by
  have h := polar_height_loss (mul_nonneg (mul_nonneg zero_le_two hc) hα)
    (mul_nonneg hR hx) hw hw'
  have hd : R * x * w / (1 - w) = R * (x / (1 - w)) - R * x := by
    rw [← mul_div_assoc, div_sub' (sub_pos.mpr hw').ne']
    ring
  rw [hd] at h
  unfold polarZ
  linarith only [h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The contact product bound from a displacement second moment.
In the paper `L = √(2 + 2t) r`. Completing a square proves the required
triangle estimate directly, without a separate norm on random fields. -/
theorem polar_contact_average {L : ℝ} (hL : 0 < L) {x x' z z' : Ω → E}
    (ha : ∀ u, ‖x u - z u‖ = 1) (hb : ∀ u, ‖x' u - z' u‖ = 1)
    (hz : ∀ u, ‖z u - z' u‖ ≤ 1)
    (ix : Integrable (fun u => ‖x u - x' u‖ ^ 2) μ)
    (ia : Integrable (fun u => ⟪x u - z u, x' u - z' u⟫_ℝ) μ)
    (hx : (∫ u, ‖x u - x' u‖ ^ 2 ∂μ) ≤ L ^ 2) :
    1 - (1 + L) ^ 2 / 2 ≤ ∫ u, ⟪x u - z u, x' u - z' u⟫_ℝ ∂μ := by
  have pt (u : Ω) : L - L ^ 2 - (L + 1) * ‖x u - x' u‖ ^ 2 ≤
      (2 * L) * ⟪x u - z u, x' u - z' u⟫_ℝ := by
    have ht : ‖(x u - z u) - (x' u - z' u)‖ ≤ ‖x u - x' u‖ + 1 := by
      rw [sub_sub_sub_comm]
      exact (norm_sub_le _ _).trans (add_le_add_right (hz u) _)
    have he := pow_le_pow_left₀ (norm_nonneg _) ht 2
    rw [norm_sub_sq_real, ha u, hb u] at he
    linarith only [mul_le_mul_of_nonneg_left he hL.le, sq_nonneg (‖x u - x' u‖ - L)]
  have il := integrable_const (μ := μ) (L - L ^ 2)
  have hi := integral_mono (il.sub' (ix.const_mul (L + 1))) (ia.const_mul (2 * L)) pt
  rw [integral_sub il (ix.const_mul (L + 1)), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul] at hi
  apply (mul_le_mul_iff_of_pos_left (mul_pos zero_lt_two hL)).mp
  linarith only [hi, mul_le_mul_of_nonneg_left hx (add_nonneg hL.le zero_le_one)]

private theorem polar_antipodal {g : Ω → ℝ} {ι : Ω → Ω} {K : ℝ}
    (hι : MeasurePreserving ι μ μ) (hg : Integrable g μ)
    (h : ∀ u, 2 * K ≤ g u + g (ι u)) : K ≤ ∫ u, g u ∂μ := by
  have hi : Integrable (fun u => g (ι u)) μ :=
    (hι.integrable_comp hg.aestronglyMeasurable).mpr hg
  have eq : (∫ u, g (ι u) ∂μ) = ∫ u, g u ∂μ := by
    have hm : AEStronglyMeasurable g (Measure.map ι μ) := by
      rw [hι.map_eq]
      exact hg.aestronglyMeasurable
    rw [← integral_map hι.aemeasurable hm, hι.map_eq]
  have hbound := integral_mono (integrable_const (2 * K) (μ := μ)) (hg.add hi) h
  simp only [Pi.add_apply, integral_add hg hi, eq, integral_const, probReal_univ,
    one_smul] at hbound
  linarith only [hbound]

/-- Support moment estimate for one pole or a mixture of two poles.
Here `β = c - q² + q²(c* - c)`. For a single pole the final width term
can be retained until the bounds for both poles have been added. -/
theorem polar_mean_bound {m c t H M α R β J : ℝ}
    (hm : 0 ≤ m) (hc : 0 ≤ c) (ht : 0 ≤ t) (hα : 0 ≤ α) (hR : 0 ≤ R)
    {F : ℝ → ℝ} {h ω : Ω → ℝ} {ι : Ω → Ω}
    (hι : MeasurePreserving ι μ μ)
    (hh : ∀ u, 0 ≤ h u) (hw : ∀ u, 0 ≤ ω u ∧ ω u < 1)
    (hp : ∀ u, h u + h (ι u) ≤ 2 * M)
    (ih : Integrable h μ) (ih₂ : Integrable (fun u => h u ^ 2) μ)
    (iw : Integrable ω μ) (ir : Integrable (fun u => h u / (1 - ω u)) μ)
    (iF : Integrable (fun u => F (h u)) μ)
    (hvar : β + t * (∫ u, h u ∂μ) ^ 2 - 2 * c * (∫ u, ω u ∂μ) ≤
      m * ((∫ u, h u ^ 2 ∂μ) - (∫ u, h u ∂μ) ^ 2))
    (hmin : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 * M →
      J ≤ α * (β + t * H ^ 2) + (polarZ F m c t H α R x + polarZ F m c t H α R y) / 2) :
    J ≤ (∫ u, F (h u) ∂μ) + R * ((∫ u, h u / (1 - ω u) ∂μ) - H) := by
  let g (u : Ω) := F (h u) - α * m * h u ^ 2 + (2 * α * (m + t) * H) * h u +
    R * (h u / (1 - ω u)) - 2 * c * α * ω u
  have i₁ := iF.sub' (ih₂.const_mul (α * m))
  have i₂ := i₁.fun_add (ih.const_mul (2 * α * (m + t) * H))
  have i₃ := i₂.fun_add (ir.const_mul R)
  have ig : Integrable g μ := i₃.sub (iw.const_mul (2 * c * α))
  have hmaj (u : Ω) : polarZ F m c t H α R (h u) + (α * (m + 2 * t) * H ^ 2 + R * H) ≤ g u :=
    polar_majorant hc hα hR (hh u) (hw u).1 (hw u).2
  have hmean : J - α * (β + t * H ^ 2) + (α * (m + 2 * t) * H ^ 2 + R * H) ≤ ∫ u, g u ∂μ := by
    apply polar_antipodal hι ig
    intro u
    linarith only [hmaj u, hmaj (ι u), hmin _ _ (hh u) (hh (ι u)) (hp u)]
  unfold g at hmean
  rw [integral_sub i₃ (iw.const_mul (2 * c * α)), integral_add i₂ (ir.const_mul R),
    integral_add i₁ (ih.const_mul (2 * α * (m + t) * H)), integral_sub iF (ih₂.const_mul (α * m))] at hmean
  simp only [integral_const_mul] at hmean
  linarith only [hmean, mul_le_mul_of_nonneg_left hvar hα,
    mul_nonneg (mul_nonneg hα (add_nonneg hm ht)) (sq_nonneg ((∫ u, h u ∂μ) - H))]

/-- From the pointwise and averaged contact products to the support variance.
On the coupled space, `D` is the product of the two unscaled contacts, and
`ω` and `ω'` are their respective height losses. Only the first two moments
of the support and the spectral inequality are needed. -/
theorem polar_variance_bound {m c cStar q t : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q)
    {h ω ω' D : Ω → ℝ}
    (hw : ∀ u, 0 ≤ ω u ∧ q ≤ 1 - ω u)
    (hw' : ∀ u, 0 ≤ ω' u ∧ q ≤ 1 - ω' u)
    (hd : ∀ u, c ≤ D u)
    (iw : Integrable ω μ) (iw' : Integrable ω' μ) (id : Integrable D μ)
    (iv : Integrable (fun u => (1 - ω u) * (1 - ω' u) * D u - q ^ 2) μ)
    (hsame : (∫ u, ω' u ∂μ) = ∫ u, ω u ∂μ)
    (hcontact : cStar ≤ ∫ u, D u ∂μ)
    (hspectral : (∫ u, (1 - ω u) * (1 - ω' u) * D u - q ^ 2 ∂μ) ≤
      -t * (∫ u, h u ∂μ) ^ 2 + m * ((∫ u, h u ^ 2 ∂μ) - (∫ u, h u ∂μ) ^ 2)) :
    c - q ^ 2 + q ^ 2 * (cStar - c) + t * (∫ u, h u ∂μ) ^ 2 - 2 * c * (∫ u, ω u ∂μ) ≤
      m * ((∫ u, h u ^ 2 ∂μ) - (∫ u, h u ∂μ) ^ 2) := by
  let C := c - q ^ 2 - q ^ 2 * c
  have pt (u : Ω) : C + q ^ 2 * D u - c * (ω u + ω' u) ≤
      (1 - ω u) * (1 - ω' u) * D u - q ^ 2 := by
    have hs : q ^ 2 ≤ (1 - ω u) * (1 - ω' u) := by
      rw [sq]
      exact mul_le_mul (hw u).2 (hw' u).2 hq (hq.trans (hw u).2)
    unfold C
    linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (hd u)),
      mul_nonneg hc (mul_nonneg (hw u).1 (hw' u).1)]
  have i₁ := (integrable_const (μ := μ) C).fun_add (id.const_mul (q ^ 2))
  have i₂ := (iw.fun_add iw').const_mul c
  have hi := (integral_mono (i₁.sub' i₂) iv pt).trans hspectral
  rw [integral_sub i₁ i₂, integral_add (integrable_const C) (id.const_mul (q ^ 2)),
    integral_const_mul, integral_const_mul, integral_add iw iw', hsame,
    integral_const, probReal_univ, one_smul] at hi
  unfold C at hi
  linarith only [hi, mul_le_mul_of_nonneg_left hcontact (sq_nonneg q)]

/-- The data used at one tangent sphere. The variance input follows from
`polar_variance_bound` with `β = c - q² + q²(c* - c)`. -/
structure PolarSupport (μ : Measure Ω) (m c t M β : ℝ) where
  h : Ω → ℝ
  ω : Ω → ℝ
  antipode : Ω → Ω
  preserving : MeasurePreserving antipode μ μ
  nonneg : ∀ u, 0 ≤ h u
  loss : ∀ u, 0 ≤ ω u ∧ ω u < 1
  width : ∀ u, h u + h (antipode u) ≤ 2 * M
  support_int : Integrable h μ
  square_int : Integrable (fun u => h u ^ 2) μ
  loss_int : Integrable ω μ
  raw_int : Integrable (fun u => h u / (1 - ω u)) μ
  variance : β + t * (∫ u, h u ∂μ) ^ 2 - 2 * c * (∫ u, ω u ∂μ) ≤
    m * ((∫ u, h u ^ 2 ∂μ) - (∫ u, h u ∂μ) ^ 2)

/-- The shifted cap function from the polar probability formula. -/
noncomputable def polarF (f : ℝ → ℝ) (M B x : ℝ) : ℝ :=
  (B / 2) * (f x - f (2 * M))

variable {m c t M β H α R B J : ℝ} {f : ℝ → ℝ}

private theorem polar_cap_bound (A : PolarSupport μ m c t M β)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (ht : 0 ≤ t) (hα : 0 ≤ α) (hR : 0 ≤ R)
    (hi : Integrable (fun u => f (A.h u)) μ)
    (hmin : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 * M →
      J ≤ α * (β + t * H ^ 2) +
        (polarZ (polarF f M B) m c t H α R x + polarZ (polarF f M B) m c t H α R y) / 2) :
    J ≤ (B / 2) * ((∫ u, f (A.h u) ∂μ) - f (2 * M)) +
      R * ((∫ u, A.h u / (1 - A.ω u) ∂μ) - H) := by
  have iF : Integrable (fun u => polarF f M B (A.h u)) μ :=
    (hi.sub' (integrable_const (f (2 * M)))).const_mul (B / 2)
  have h := polar_mean_bound hm hc ht hα hR A.preserving A.nonneg A.loss A.width
    A.support_int A.square_int A.loss_int A.raw_int iF A.variance hmin
  unfold polarF at h
  rw [integral_const_mul, integral_sub hi (integrable_const _), integral_const,
    probReal_univ, one_smul] at h
  exact h

/-- Section 11, the lower bound for the sum of the two polar probabilities.
Each integral divided by two is the probability at one pole. Using the same
pole twice gives the single-patch estimate after dividing by two. -/
theorem polar_pair_probability {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (A : PolarSupport μ m c t M β) (A' : PolarSupport ν m c t M β)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (ht : 0 ≤ t) (hα : 0 ≤ α) (hR : 0 ≤ R)
    (hB : 0 < B)
    (hi : Integrable (fun u => f (A.h u)) μ)
    (hi' : Integrable (fun u => f (A'.h u)) ν)
    (hw : (∫ u, A.h u / (1 - A.ω u) ∂μ) + (∫ u, A'.h u / (1 - A'.ω u) ∂ν) ≤ 2 * H)
    (hmin : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 2 * M →
      J ≤ α * (β + t * H ^ 2) +
        (polarZ (polarF f M B) m c t H α R x + polarZ (polarF f M B) m c t H α R y) / 2) :
    f (2 * M) + 2 * J / B ≤ (∫ u, f (A.h u) ∂μ) / 2 + (∫ u, f (A'.h u) ∂ν) / 2 := by
  rw [add_comm (f _), ← le_sub_iff_add_le, div_le_iff₀ hB]
  linarith only [polar_cap_bound A hm hc ht hα hR hi hmin,
    polar_cap_bound A' hm hc ht hα hR hi' hmin, mul_le_mul_of_nonneg_left hw hR]

/-- For a continuous cap function the lower bound holds with the actual
minimum on the triangle, without assuming a numerical certificate. -/
theorem polar_pair_minimum {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (A : PolarSupport μ m c t M β) (A' : PolarSupport ν m c t M β)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (ht : 0 ≤ t) (hα : 0 ≤ α) (hR : 0 ≤ R)
    (hB : 0 < B) (hM : 0 ≤ M) (hf : Continuous f)
    (hi : Integrable (fun u => f (A.h u)) μ)
    (hi' : Integrable (fun u => f (A'.h u)) ν)
    (hw : (∫ u, A.h u / (1 - A.ω u) ∂μ) + (∫ u, A'.h u / (1 - A'.ω u) ∂ν) ≤ 2 * H) :
    let Z := polarZ (polarF f M B) m c t H α R
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 2 * M ∧
      (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v ≤ 2 * M →
        (Z x + Z y) / 2 ≤ (Z u + Z v) / 2) ∧
      f (2 * M) + 2 * (α * (β + t * H ^ 2) + (Z x + Z y) / 2) / B ≤
        (∫ u, f (A.h u) ∂μ) / 2 + (∫ u, f (A'.h u) ∂ν) / 2 := by
  have hF : Continuous (polarF f M B) := by unfold polarF; fun_prop
  obtain ⟨x, y, hx, hy, hxy, hmin⟩ := polar_triangle_min hF m c t H α R hM
  refine ⟨x, y, hx, hy, hxy, hmin, ?_⟩
  exact polar_pair_probability A A' hm hc ht hα hR hB hi hi' hw
    (fun u v hu hv huv => add_le_add_right (hmin u v hu hv huv) _)

end BorsukParity
