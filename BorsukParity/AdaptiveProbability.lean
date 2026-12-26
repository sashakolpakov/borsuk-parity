module

public import BorsukParity.AdaptiveGeometry
public import BorsukParity.AdaptiveZ
public import BorsukParity.BallPatch
public import BorsukParity.PatchAveraging

@[expose] public section

/-! From an adaptive triangle certificate to the sum of probabilities
of two opposite patches, or twice the probability for a single ball.
In unnormalized units the removed tail is constant and cancels exactly
when passing back to probability. -/

open MeasureTheory Set Metric Filter
open scoped InnerProductSpace

namespace BorsukParity.Adaptive
open SphereLaw PolarField

private theorem cap_scale {d q : ℝ} (hB : 0 < mass d) (x : ℝ) :
    mass d / 2 * area d q x = balancedCap d 1 (x/q) := by
  unfold area balancedCap
  rw [integral_const_mul,integral_const_mul]
  field_simp

private theorem adjusted_triangle {v : Params} (hB : 0 < mass v.d)
    (hz : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 2*val v.M → 2*val v.T ≤ v.Z x + v.Z y) :
    let q := val v.q
    let M := val v.M
    let β := val v.c - q^2 + q^2 * (val v.cs - val v.c)
    let z := polarZ (polarF (area v.d q) M (mass v.d)) (↑(v.d-1):ℝ)
      (val v.c) (val v.t) (val v.H) (val v.A) (val v.R)
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 2*M →
      val v.T - mass v.d / 2 * area v.d q (2*M) ≤
        val v.A * (β + val v.t * (val v.H)^2) + (z x + z y)/2 := by
  intro q M β z x y hx hy hxy
  have h := hz x y hx hy hxy
  have he (u : ℝ) :
      polarF (area v.d q) M (mass v.d) u =
        balancedCap v.d 1 (u/q) - mass v.d / 2 * area v.d q (2*M) := by
    rw [polarF,mul_sub,cap_scale hB]
  unfold z polarZ
  rw [he,he]
  unfold Params.Z polarZ at h
  unfold β q M
  linarith only [h]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {v : Params} (h : Geometry v) (hd : Module.finrank ℝ E = v.d)

private theorem patch_variation
    (ha : ∀ p : Directions E, HasSupportAveraging
      (fiberLaw p hd (by have := h.hd; omega)) (↑(v.d-1):ℝ) (val v.t))
    {A : Set E} {w : E} (hw : ContactWitness A w (val v.r))
    (hdist : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ 1+2*val v.r)
    (F : PolarField A (val v.q) (val v.M)) :
    F.Variation hd (by have := h.hd; omega) (↑(v.d-1):ℝ) (val v.c) (val v.t)
      (val v.c - (val v.q)^2 + (val v.q)^2 * (val v.cs - val v.c)) := by
  have hd' : 2 ≤ v.d := by have := h.hd; omega
  apply F.variation_of_contact hd hd' (val_nonneg _) _ (ha F.p)
  · intro π hπ hx
    exact h.hstar.trans (F.witness_energy hw (π := π) h.hr h.ht
      (fun x => hx x w (val v.r)))
  · intro u z
    have h₀ := pow_le_pow_left₀ dist_nonneg
      (hdist _ (F.mem u) _ (F.mem z)) 2
    rw [dist_eq_norm,norm_sub_sq_real,F.unit _ (F.mem u),F.unit _ (F.mem z)] at h₀
    linarith only [h₀,h.hc']

private theorem field_probability
    (hz : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 2*val v.M → 2*val v.T ≤ v.Z x + v.Z y)
    {A B : Set E} (F : PolarField A (val v.q) (val v.M)) (G : PolarField B (val v.q) (val v.M))
    (hv : F.Variation hd (by have := h.hd; omega) (↑(v.d-1):ℝ) (val v.c) (val v.t)
      (val v.c - (val v.q)^2 + (val v.q)^2 * (val v.cs - val v.c)))
    (hv' : G.Variation hd (by have := h.hd; omega) (↑(v.d-1):ℝ) (val v.c) (val v.t)
      (val v.c - (val v.q)^2 + (val v.q)^2 * (val v.cs - val v.c)))
    (hw : (∫ u, F.raw u ∂F.law hd (by have := h.hd; omega)) +
      (∫ u, G.raw u ∂G.law hd (by have := h.hd; omega)) ≤ 2*val v.H) :
    (v.success:ℝ)/10^50 ≤ uniform.real (positivePolar A) + uniform.real (positivePolar B) := by
  have hd' : 2 ≤ v.d := by have := h.hd; omega
  have hB := (mass_bounds (by exact_mod_cast hd' : 2 ≤ (v.d:ℝ))).1
  have he := F.evaluation hd hd'
  have he' := G.evaluation hd hd'
  rw [he.2,he'.2]
  refine h.hp.trans ?_
  rw [show 2*val v.T / mass v.d = area v.d (val v.q) (2*val v.M) +
      2*(val v.T - mass v.d / 2 * area v.d (val v.q) (2*val v.M)) / mass v.d
    by field_simp; ring]
  refine polar_pair_probability (F.support hd hd' hv) (G.support hd hd' hv')
    (Nat.cast_nonneg _) (val_nonneg _) h.ht.le (val_nonneg _) (val_nonneg _) hB
    he.1 he'.1 ?_ (adjusted_triangle hB hz)
  change (∫ u, F.h u / (1-F.ω u) ∂F.law hd hd') +
    (∫ u, G.h u / (1-G.ω u) ∂G.law hd hd') ≤ 2*val v.H
  simp_rw [F.recover,G.recover]
  exact hw

/-- The triangle bound in the units of the certificate yields the
success probability in the units of the published table. -/
theorem paired_probability
    (hz : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 2*val v.M → 2*val v.T ≤ v.Z x + v.Z y)
    (ha : ∀ p : Directions E, HasSupportAveraging
      (fiberLaw p hd (by have := h.hd; omega)) (↑(v.d-1):ℝ) (val v.t)) :
    PairedPatchBound (uniform (E := E)) (val v.r) ((v.success:ℝ)/10^50) := by
  have hd' : 2 ≤ v.d := by have := h.hd; omega
  intro Y hy hdiam w _ hne
  obtain ⟨u,_,hu⟩ := common_patch_chord hne
  obtain ⟨F⟩ := exists_of_patch hd hd' hy hdiam hne h.hr h.hr' h.haux h.haux' h.hq h.hq' h.hM
  obtain ⟨G⟩ := exists_of_patch hd hd' hy hdiam ⟨-u,hu⟩ h.hr h.hr' h.haux h.haux' h.hq h.hq' h.hM
  have hv := patch_variation h hd ha (patch_witness hy.isCompact hdiam Subset.rfl)
    (patchContacts_dist hy.isCompact hdiam) F
  have hv' := patch_variation h hd ha (patch_witness hy.isCompact hdiam Subset.rfl)
    (patchContacts_dist hy.isCompact hdiam) G
  exact field_probability h hd hz F G hv hv' (F.paired_raw_width hd hd' hy hdiam G h.hH)

private theorem single_width {A : Set E} (F : PolarField A (val v.q) (val v.M))
    (hHM : val v.M ≤ val v.H) :
    (∫ u, F.raw u ∂F.law hd (by have := h.hd; omega)) +
      (∫ u, F.raw u ∂F.law hd (by have := h.hd; omega)) ≤ 2*val v.H := by
  have hd' : 2 ≤ v.d := by have := h.hd; omega
  have hm : Measurable F.raw := measurable_subtype_coe.inner F.measurable
  have hi : Integrable F.raw (F.law hd hd') := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun u => ?_)
    exact (norm_inner_le_norm (𝕜 := ℝ) (u:E) (F.g u)).trans_eq
      (by rw [u.property.1,F.unit _ (F.mem u),one_mul])
  have ho := F.opposite_law hd hd'
  have hi' : Integrable (fun u => F.raw (F.opposite u)) (F.law hd hd') :=
    ho.integrable_comp_of_integrable hi
  have he : (∫ u, F.raw (F.opposite u) ∂F.law hd hd') = ∫ u, F.raw u ∂F.law hd hd' := by
    rw [← integral_map ho.measurable.aemeasurable hm.aestronglyMeasurable,ho.map_eq]
  have hw (u : TangentDirections F.p) : F.raw u + F.raw (F.opposite u) ≤ 2 * val v.H := by
    have hdif := real_inner_le_norm (u:E) (F.g u - F.g (F.opposite u))
    rw [u.property.1, one_mul, ← dist_eq_norm, inner_sub_right] at hdif
    change ⟪(u:E),F.g u⟫_ℝ + ⟪-(u:E),F.g (F.opposite u)⟫_ℝ ≤ _
    rw [inner_neg_left, ← sub_eq_add_neg]
    exact hdif.trans ((F.span _ (F.mem _) _ (F.mem _)).trans
      (mul_le_mul_of_nonneg_left hHM zero_le_two))
  have hiw := integral_mono (hi.fun_add hi') (integrable_const _) hw
  rwa [integral_add hi hi',he,integral_const,probReal_univ,one_smul] at hiw

/-- When the height allowance dominates the radius bound, repeat the
same field at both poles. Compact approximation only needs the finite
subsets of contacts of the given ball. -/
theorem single_probability
    (hz : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 2*val v.M → 2*val v.T ≤ v.Z x + v.Z y)
    (ha : ∀ p : Directions E, HasSupportAveraging
      (fiberLaw p hd (by have := h.hd; omega)) (↑(v.d-1):ℝ) (val v.t))
    (hHM : val v.M ≤ val v.H) :
    BallPatchBound (uniform (E := E)) (val v.r) ((v.success:ℝ)/(2*10^50)) := by
  intro X hX hdiam z hne
  have hd' : 2 ≤ v.d := by have := h.hd; omega
  have hdim : 2 ≤ (v.d:ℝ) := by exact_mod_cast hd'
  have hK := (by norm_num : (0:ℝ) ≤ 1/2).trans (normalizer_lower hdim)
  have hdist := ballContacts_dist hX hdiam z (val v.r)
  have hpair (a) (ha : a ∈ ballContacts X z (val v.r))
      (b) (hb : b ∈ ballContacts X z (val v.r)) : 0 < ⟪a,b⟫_ℝ := by
    have hs := (pow_le_pow_left₀ dist_nonneg (hdist a ha b hb) 2).trans_lt h.hr'
    rw [dist_eq_norm,norm_sub_sq_real,ballContacts_unit _ ha,ballContacts_unit _ hb] at hs
    linarith only [hs]
  obtain ⟨u,hu⟩ := hne
  let p : Directions E := ⟨u,ballContacts_unit _ hu⟩
  apply polar_bound_of_finite (one_lt_two.trans_le hdim) hK (fiber_cotangent p hd hd')
    (compact_ballContacts hX z _) ⟨u,hu⟩ (hpair u hu)
  intro A hA hf hn
  have hw := ball_witness hX hdiam hA
  have ht := hw.height hf (fun a ha b hb => hpair a (hA ha) b (hA hb)) hd (by omega)
    h.hr h.haux h.haux' h.hq'
  have hdA (a) (ha : a ∈ A) (b) (hb : b ∈ A) := hdist a (hA ha) b (hA hb)
  obtain ⟨F⟩ := exists_of_height hf hn hw.1 (fun a ha b hb => (hdA a ha b hb).trans h.hM) h.hq ht
  have hv := patch_variation h hd ha hw hdA F
  have hh := field_probability h hd hz F F hv hv (single_width h hd F hHM)
  linarith only [hh]

end BorsukParity.Adaptive
