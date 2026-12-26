module

public import BorsukParity.TriangleMesh
public import BorsukParity.SphereLaw
public import BorsukParity.Pole
public import BorsukParity.PairPolars
public import BorsukParity.PatchHeight

@[expose] public section

/-! From finite patches to the two supports used by the mesh in §11.
A norm minimizer in the convex hull supplies the pole. After choosing a
maximizer, dividing its scaled support by the retained height recovers
the unscaled inner product exactly. -/

open Set MeasureTheory Filter
open scoped InnerProductSpace

namespace BorsukParity
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E]

structure PolarField (A : Set E) (q M : ℝ) where
  p : Directions E
  g : TangentDirections p → E
  fin : A.Finite
  nonempty : A.Nonempty
  unit : ∀ a ∈ A, ‖a‖ = 1
  span : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ 2*M
  pos : 0 < q
  height : ∀ a ∈ A, q ≤ ⟪(p:E),a⟫_ℝ
  measurable : Measurable g
  mem : ∀ u, g u ∈ A
  max : ∀ u, polarSlope A p u = ⟪(u:E),g u⟫_ℝ / ⟪(p:E),g u⟫_ℝ
  nonneg : ∀ u : TangentDirections p, 0 ≤ ⟪(u:E),g u⟫_ℝ

namespace PolarField
variable {A : Set E} {q M : ℝ}

theorem exists_of_height [BorelSpace E] [FiniteDimensional ℝ E]
    (hf : A.Finite) (hn : A.Nonempty) (hu : ∀ a ∈ A, ‖a‖ = 1)
    (hw : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ 2*M)
    (hq : 0 < q) (hh : ∀ v ∈ convexHull ℝ A, q ≤ ‖v‖) : Nonempty (PolarField A q M) := by
  have hconv := convex_convexHull ℝ A
  obtain ⟨v, hv, he⟩ := exists_norm_eq_iInf_of_complete_convex
    (hn.mono (subset_convexHull ℝ A)) (hf.isCompact_convexHull ℝ).isComplete hconv 0
  have hv' := hq.trans_le (hh v hv)
  let p : Directions E := ⟨‖v‖⁻¹ • v, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv'), inv_mul_cancel₀ hv'.ne']⟩
  have hp (a) (ha : a ∈ A) : q ≤ ⟪(p:E),a⟫_ℝ := by
    have h := (norm_eq_iInf_iff_real_inner_le_zero hconv hv).mp he a
      (subset_convexHull ℝ A ha)
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    change q ≤ ⟪‖v‖⁻¹ • v, a⟫_ℝ
    rw [real_inner_smul_left, le_inv_mul_iff₀ hv']
    exact (mul_le_mul_of_nonneg_left (hh v hv) hv'.le).trans (by linarith)
  let f (u : TangentDirections p) (a : E) := ⟪(u:E),a⟫_ℝ / ⟪(p:E),a⟫_ℝ
  obtain ⟨g, hm, hmem, hm', _⟩ := choose_maximizer hf hn f
    (fun _ hg => (measurable_subtype_coe.inner hg).div (measurable_const.inner hg))
  refine ⟨p, g, hf, hn, hu, hw, hq, hp, hm, hmem, ?_, ?_⟩
  · intro u
    exact IsGreatest.csSup_eq ⟨mem_image_of_mem (f u) (hmem u),
      fun _ hy => by obtain ⟨a,ha,rfl⟩ := hy; exact hm' u a ha⟩
  intro u
  by_contra! h
  have hs : A ⊆ {a | innerₗ E (u:E) a < 0} := by
    intro a ha
    have hlt := (hm' u a ha).trans_lt (div_neg_of_neg_of_pos h (hq.trans_le (hp _ (hmem u))))
    have := (div_lt_iff₀ (hq.trans_le (hp _ ha))).mp hlt
    rwa [zero_mul] at this
  have hlt : ⟪(u:E), v⟫_ℝ < 0 :=
    convexHull_min hs (convex_halfSpace_lt (innerₗ E (u:E)).isLinear 0) hv
  have he' : ⟪‖v‖⁻¹ • v, (u:E)⟫_ℝ = 0 := u.property.2
  rw [real_inner_smul_left, real_inner_comm] at he'
  exact (mul_neg_of_pos_of_neg (inv_pos.mpr hv') hlt).ne he'

variable (F : PolarField A q M)

def raw (u : TangentDirections F.p) := ⟪(u:E),F.g u⟫_ℝ

def factor (u : TangentDirections F.p) := q / ⟪(F.p:E),F.g u⟫_ℝ

def h (u : TangentDirections F.p) := F.raw u * F.factor u

def ω (u : TangentDirections F.p) := 1 - F.factor u

def opposite (u : TangentDirections F.p) : TangentDirections F.p :=
  ⟨-(u:E), (norm_neg _).trans u.property.1, by rw [inner_neg_right,u.property.2,neg_zero]⟩

theorem bounds (u : TangentDirections F.p) : 0 < F.factor u ∧ F.factor u ≤ 1 := by
  have hq := F.height _ (F.mem u)
  exact ⟨div_pos F.pos (F.pos.trans_le hq), (div_le_one (F.pos.trans_le hq)).mpr hq⟩

theorem scaled (u : TangentDirections F.p) : F.h u / q = polarSlope A F.p u := by
  rw [F.max, h, raw, factor, ← mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ F.pos.ne']

theorem recover (u : TangentDirections F.p) : F.h u / (1-F.ω u) = F.raw u := by
  rw [ω, sub_sub_cancel, h, mul_div_cancel_right₀ _ (F.bounds u).1.ne']

theorem lower (u : TangentDirections F.p) : 0 ≤ F.h u :=
  mul_nonneg (F.nonneg u) (F.bounds u).1.le

theorem upper (u : TangentDirections F.p) : F.h u ≤ F.raw u :=
  mul_le_of_le_one_right (F.nonneg u) (F.bounds u).2

theorem width (u : TangentDirections F.p) : F.h u + F.h (F.opposite u) ≤ 2*M := by
  refine (add_le_add (F.upper u) (F.upper _)).trans ?_
  have hw := real_inner_le_norm (u:E) (F.g u - F.g (F.opposite u))
  rw [u.property.1, one_mul, ← dist_eq_norm, inner_sub_right] at hw
  change ⟪(u:E),F.g u⟫_ℝ + ⟪-(u:E),F.g (F.opposite u)⟫_ℝ ≤ _
  rw [inner_neg_left, ← sub_eq_add_neg]
  exact hw.trans (F.span _ (F.mem _) _ (F.mem _))

variable [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] {d : ℕ}
  (hd : Module.finrank ℝ E = d) (hd' : 2 ≤ d)

open SphereLaw
abbrev law := fiberLaw F.p hd hd'

theorem opposite_law : MeasurePreserving F.opposite (F.law hd hd') (F.law hd hd') := by
  have hm : Measurable F.opposite := measurable_subtype_coe.neg.subtype_mk
  have he : MeasurableEmbedding (fun u : TangentDirections F.p => (u:E)) :=
    MeasurableEmbedding.subtype_coe ((isClosed_eq continuous_norm continuous_const).inter
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)).measurableSet
  refine ⟨hm, he.map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe hm]
  exact (fiber_antipodal F.p hd hd').map_eq

def Variation (m c t β : ℝ) : Prop :=
  let ν := F.law hd hd'
  β + t * (∫ u, F.h u ∂ν)^2 - 2*c*(∫ u, F.ω u ∂ν) ≤
    m * ((∫ u, F.h u ^ 2 ∂ν) - (∫ u, F.h u ∂ν)^2)

def support {m c t β : ℝ} (hv : F.Variation hd hd' m c t β) :
    PolarSupport (F.law hd hd') m c t M β := by
  have hr : Measurable F.raw := measurable_subtype_coe.inner F.measurable
  have hf : Measurable F.factor := measurable_const.div (measurable_const.inner F.measurable)
  have hh : Measurable F.h := hr.mul hf
  have hb (u) : F.raw u ≤ 1 := (real_inner_le_norm _ _).trans_eq (by
    rw [u.property.1, F.unit _ (F.mem u), one_mul])
  have bound {f : TangentDirections F.p → ℝ} (hm : Measurable f)
      (h : ∀ u, f u ∈ Icc (0:ℝ) 1) : Integrable f (F.law hd hd') :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_of_nonneg (h u).1]; exact (h u).2)
  refine ⟨F.h,F.ω,F.opposite,F.opposite_law hd hd',F.lower,?_,F.width,
    bound hh (fun u => ⟨F.lower u,(F.upper u).trans (hb u)⟩),?_,?_,?_,hv⟩
  · intro u
    exact ⟨sub_nonneg.mpr (F.bounds u).2, sub_lt_self _ (F.bounds u).1⟩
  · exact bound (hh.pow_const 2) fun u => ⟨sq_nonneg _,
      pow_le_one₀ (F.lower _) ((F.upper u).trans (hb u))⟩
  · exact bound (measurable_const.sub hf) fun u =>
      ⟨sub_nonneg.mpr (F.bounds u).2, sub_le_self _ (F.bounds u).1.le⟩
  · simp_rw [F.recover]
    exact bound hr fun u => ⟨F.nonneg u,hb u⟩

open Metric

include hd hd' in
omit [Nontrivial E] in
theorem exists_of_patch {Y : Set E} {z : E} {r s : ℝ} (hy : Y.Finite) (hdiam : diam Y = 1)
    (hn : (patchContacts Y z r).Nonempty) (hr : 0 < r) (hr' : (1+2*r)^2 < 2)
    (hs : 0 < s) (hs' : ((d:ℝ)-1)/d ≤ 2*s^2) (hq : 0 < q)
    (hq' : q^2 + (r+s)^2 ≤ 1) (hM : 1+2*r ≤ 2*M) :
    Nonempty (PolarField (patchContacts Y z r) q M) := by
  have hf : (patchContacts Y z r).Finite := by
    apply ((hy.prod hy).image (fun p : E × E => p.1 - p.2)).subset
    rintro _ ⟨x,y,a,_,_,_,rfl⟩
    exact ⟨(x,a), ⟨x.property,a.property⟩, rfl⟩
  have hw := patchContacts_dist (z := z) (r := r) hy.isCompact hdiam
  refine exists_of_height hf hn patchContacts_unit
    (fun a ha b hb => (hw a ha b hb).trans hM) hq ?_
  apply patch_height hy.isCompact hdiam hf Subset.rfl _ hd (by omega) hr hs hs' hq'
  intro a ha b hb
  have h := (pow_le_pow_left₀ dist_nonneg (hw a ha b hb) 2).trans_lt hr'
  rw [dist_eq_norm, norm_sub_sq_real, patchContacts_unit _ ha, patchContacts_unit _ hb] at h
  linarith

def area (d q : ℝ) (x : ℝ) := balancedCap d (2 / mass d) (x/q)

theorem evaluation :
    Integrable (fun u => area d q (F.h u)) (F.law hd hd') ∧
    uniform.real (positivePolar A) = (∫ u, area d q (F.h u) ∂F.law hd hd')/2 := by
  have hdim : 2 ≤ (d:ℝ) := by exact_mod_cast hd'
  have hk := (by norm_num : (0:ℝ) ≤ 1/2).trans (normalizer_lower hdim)
  have hp := fun a ha => F.pos.trans_le (F.height a ha)
  simp only [area,F.scaled]
  exact ⟨integrable_polar_cap (one_lt_two.trans_le hdim) hk F.fin.isCompact F.nonempty hp,
    polar_integral (one_lt_two.trans_le hdim) hk (fiber_cotangent F.p hd hd')
      F.fin.isCompact F.nonempty hp⟩

variable {m c t H α R β step : ℝ} {n : ℕ} {z : ℕ → ℝ}

/-- The mesh, the two support variance inequalities and one bound on the
sum of the unscaled means yield the sum of actual polar probabilities. -/
theorem mesh_probability {A' : Set E} (G : PolarField A' q M)
    (hv : F.Variation hd hd' m c t β) (hv' : G.Variation hd hd' m c t β)
    (hw : (∫ u, F.raw u ∂F.law hd hd') + (∫ u, G.raw u ∂G.law hd hd') ≤ 2*H)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (ht : 0 ≤ t) (hα : 0 ≤ α) (hR : 0 ≤ R)
    (hn : 0 < n) (hs : 0 < step) (hspan : (n:ℝ)*step = 2*M)
    (hz : PolarMesh (meshCap d q M (mass d)) m c t H α R z n step) :
    area d q (2*M) + 2*(α*(β+t*H^2) + (meshScan z n n).2/2) / mass d ≤
      uniform.real (positivePolar A) + uniform.real (positivePolar A') := by
  have he := F.evaluation hd hd'
  have he' := G.evaluation hd hd'
  rw [he.2, he'.2]
  refine polar_pair_mesh (F.support hd hd' hv) (G.support hd hd' hv')
    hm hc ht hα hR (mass_bounds (by exact_mod_cast hd' : 2 ≤ (d:ℝ))).1
    he.1 he'.1 ?_ hn hs hspan hz
  change (∫ u, F.h u / (1-F.ω u) ∂F.law hd hd') +
    (∫ u, G.h u / (1-G.ω u) ∂G.law hd hd') ≤ 2*H
  simp_rw [F.recover,G.recover]
  exact hw

/-- Reduction for the small-dimension table rows, for which only the
sum of the probabilities on opposite patches is needed. -/
theorem pairedPatchBound_of_mesh {r s P : ℝ} (hr : 0 < r) (hr' : (1+2*r)^2 < 2)
    (haux : 0 < s) (haux' : ((d:ℝ)-1)/d ≤ 2*s^2) (hq : 0 < q)
    (hq' : q^2 + (r+s)^2 ≤ 1) (hM : 1+2*r ≤ 2*M)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (ht : 0 ≤ t) (hα : 0 ≤ α) (hR : 0 ≤ R)
    (hn : 0 < n) (hs : 0 < step) (hspan : (n:ℝ)*step = 2*M)
    (hz : PolarMesh (meshCap d q M (mass d)) m c t H α R z n step)
    (hp : P ≤ area d q (2*M) + 2*(α*(β+t*H^2) + (meshScan z n n).2/2) / mass d)
    (hpair : ∀ Y : Set E, Y.Finite → diam Y = 1 → ∀ v : E, ‖v‖^2+r^2 = 1 →
      ∀ F : PolarField (patchContacts Y v r) q M,
      ∀ G : PolarField (patchContacts Y (-v) r) q M,
        F.Variation hd hd' m c t β ∧ G.Variation hd hd' m c t β ∧
        (∫ u, F.raw u ∂F.law hd hd') + (∫ u, G.raw u ∂G.law hd hd') ≤ 2*H) :
    PairedPatchBound (uniform (E := E)) r P := by
  intro Y hy hdiam v hvr hne
  obtain ⟨u,_,hu⟩ := common_patch_chord hne
  obtain ⟨F⟩ := exists_of_patch hd hd' hy hdiam hne hr hr' haux haux' hq hq' hM
  obtain ⟨G⟩ := exists_of_patch hd hd' hy hdiam ⟨-u,hu⟩ hr hr' haux haux' hq hq' hM
  obtain ⟨hv,hv',hw⟩ := hpair Y hy hdiam v hvr F G
  exact hp.trans (F.mesh_probability hd hd' G hv hv' hw hm hc ht hα hR hn hs hspan hz)

end PolarField
end
end BorsukParity
