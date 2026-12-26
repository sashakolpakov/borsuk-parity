module

public import BorsukParity.LatitudeSampling
public import BorsukParity.CompactPolar
public import BorsukParity.SphereLatitude

@[expose] public section

/-! Uniform spherical reduction of Theorem 15. The remaining inputs on
the tangent sphere are the variance and spectral estimates and the joint
frame law. They are needed only for finite sets of unit contacts. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace BorsukParity

open SphereLaw

noncomputable def latitudeCosine (d : ℕ) : ℝ := 1-(1+2*(1/(d:ℝ)))^2/2

/-- Sampling required only at a balanced pole of a finite contact set.
The constant 72 accommodates both the variance and the α moment. -/
def HasLatitudeSamplers : Prop :=
  ∀ (d : ℕ) (hd : 5 ≤ d),
    letI : NeZero d := ⟨by omega⟩
    ∀ (A : Set (EuclideanSpace ℝ (Fin d))) (p : Directions (EuclideanSpace ℝ (Fin d)))
      (z : ℝ) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      A.Finite → A.Nonempty → (∀ a ∈ A, ‖a‖ = 1) →
      (∀ a ∈ A, ∀ b ∈ A, latitudeCosine d ≤ ⟪a,b⟫_ℝ) →
      0.4999999 ≤ latitudeCosine d →
      IsBalancedPole A (latitudeCosine d)
        (uniform.map (fun w : Directions (EuclideanSpace ℝ (Fin d)) =>
          -(w : EuclideanSpace ℝ (Fin d)))) (p : EuclideanSpace ℝ (Fin d)) z g →
      HasLatitudeFrames (fiberLaw p (by simp) (by omega : 2 ≤ d)) g
        (coordLaw 3) (coordLaw ((d:ℝ)-2)) d 72

/-- The hypotheses in one dimension. The tangent law and both extra
coordinate distributions are fixed here by normalized spherical volume. -/
def LatitudeHypotheses (d : ℕ) (L : ℝ) : Prop :=
  ∀ hd : 2 ≤ d,
    letI : NeZero d := ⟨by omega⟩
    ∀ A : Set (EuclideanSpace ℝ (Fin d)), A.Finite → A.Nonempty →
      (∀ a ∈ A, ‖a‖ = 1) → (∀ a ∈ A, ∀ b ∈ A, latitudeCosine d ≤ ⟪a,b⟫_ℝ) →
      ∀ p : Directions (EuclideanSpace ℝ (Fin d)),
        LatitudeMoments A (latitudeCosine d) uniform p
          (fiberLaw p (by simp) hd) (coordLaw 3) (coordLaw ((d:ℝ)-2)) d L

theorem latitude_dimension {d : ℕ} (hd : 5 ≤ d)
    {ε : ℝ} (he : ε = retentionTolerance (d-1)) (he' : ε ≤ 0.0000001) :
    0 ≤ ε ∧ 1/(d:ℝ) ≤ ε ∧ 0.4999999 ≤ latitudeCosine d ∧
      1/2-ε ≤ latitudeCosine d := by
  have hε : 0 ≤ ε := by rw [he]; unfold retentionTolerance; positivity
  have h4 : ε^4 = (↑(d-1):ℝ)⁻¹ := by
    rw [he]
    unfold retentionTolerance
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have hr : 1/(d:ℝ) ≤ ε/4 := by
    calc
      _ ≤ (↑(d-1):ℝ)⁻¹ := by
        rw [one_div]
        apply inv_anti₀ (by exact_mod_cast (show 0 < d-1 by omega))
        exact_mod_cast (show d-1 ≤ d by omega)
      _ = ε * ε^3 := by rw [← h4]; ring
      _ ≤ ε * (0.5)^3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hε (by linarith) 3) hε
      _ ≤ _ := by linarith
  have h : 1/2-ε ≤ latitudeCosine d := by
    unfold latitudeCosine
    have h1 : 1/(d:ℝ) ≤ 1 := by linarith
    linarith only [hr,mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1/(d:ℝ) by positivity)]
  exact ⟨hε,by linarith,by linarith,h⟩

/-- A lower bound on each compact patch follows from the three remaining
finite-set hypotheses, uniformly in the patch and with polynomial loss. -/
theorem latitude_estimate_of_moments {L : ℝ}
    (h : ∀ᶠ d in atTop, LatitudeHypotheses d L) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1.18468) ∧ LatitudeEstimate c := by
  obtain ⟨δ, hδ, hlo⟩ := latitude_conditional_expectation
  refine latitude_estimate_of_polynomial_loss (A := 16) (by norm_num) 4 ?_
  have he : Tendsto (fun d : ℕ => retentionTolerance (d-1)) atTop (𝓝 0) :=
    retentionTolerance_tendsto.comp (tendsto_sub_atTop_nat 1)
  have ht : Tendsto (fun d : ℕ => 20 * L * retentionTolerance (d-1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using! he.const_mul (20*L)
  have hv : Tendsto (fun d : ℕ => L / (↑(d-1) : ℝ)) atTop (𝓝 0) := by
    simp only [div_eq_mul_inv]
    simpa only [mul_zero] using! ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.comp
      (tendsto_sub_atTop_nat 1)).const_mul L
  filter_upwards [eventually_ge_atTop 5, h, latitude_small_support,
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.0000001)),
    he.eventually (gt_mem_nhds (div_pos hδ (by norm_num : (0:ℝ) < 400))),
    ht.eventually (gt_mem_nhds zero_lt_one),
    hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10^14))]
    with d hd hm hsmall hε herr ht' hv'
  have hd₂ : 2 ≤ d := by omega
  have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hd₂' : (2:ℝ) ≤ d := by exact_mod_cast hd₂
  have hd₁ : (1:ℝ) ≤ d := by linarith
  let : NeZero d := ⟨by omega⟩
  let E := EuclideanSpace ℝ (Fin d)
  have hdim : Module.finrank ℝ E = d := by simp [E]
  let ν (p : Directions E) := fiberLaw p hdim hd₂
  have hlaw (p : Directions E) := fiber_cotangent p hdim hd₂
  have hK := normalizer_lower hd₂'
  have hX := coord_probability (by norm_num : (2:ℝ) ≤ 3)
  have hY := coord_probability (by linarith : (2:ℝ) ≤ (d:ℝ)-2)
  obtain ⟨he₀, hr, hc, hc'⟩ := latitude_dimension hd rfl hε.le
  have hr' : 1/(d:ℝ) ≤ 0.00001 := by linarith
  have hr₀ : 0 < 1/(d:ℝ) := by positivity
  refine ⟨uniform, inferInstance, fun A hA hne hu hdiam => ?_⟩
  have hpair (x : E) (hx : x ∈ A) (y : E) (hy : y ∈ A) : latitudeCosine d ≤ ⟪x,y⟫_ℝ := by
    have hxy := pow_le_pow_left₀ dist_nonneg (hdiam x hx y hy) 2
    rw [dist_eq_norm, norm_sub_sq_real, hu _ hx, hu _ hy] at hxy
    unfold latitudeCosine
    linarith only [hxy]
  obtain ⟨x,hx⟩ := hne
  let p : Directions E := ⟨x,hu x hx⟩
  refine polar_bound_of_finite (one_lt_two.trans_le hd₂') (by linarith) (hlaw p)
    hA ⟨_,hx⟩ (fun y hy => lt_of_lt_of_le (by linarith : 0 < latitudeCosine d) (hpair x hx y hy)) ?_
  intro B hB hf hn
  have hu' := fun x (hx : x ∈ B) => hu x (hB hx)
  have hp := fun x (hx : x ∈ B) y (hy : y ∈ B) => hpair x (hB hx) y (hB hy)
  have hdist := fun x (hx : x ∈ B) y (hy : y ∈ B) => hdiam x (hB hx) y (hB hy)
  rcases latitude_patch_alternatives (ν := ν) hd₂' hK hf hn hu' hp hdist hc hc' rfl he₀
      (by linarith) hv'.le le_rfl hr (coord_lower (by linarith : 3 ≤ (d:ℝ)-2))
      (coordX hr₀ hr') (coordY hd' hr') hlaw (fun p => fiber_antipodal p hdim hd₂)
      (hm hd₂ B hf hn hu' hp) hsmall with hdir | hret
  · apply le_trans _ hdir
    rw [div_eq_mul_inv, ← mul_inv, mul_comm (1.18468^d)]
    apply inv_anti₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith [one_le_pow₀ hd₁ (n := 4)]) (by positivity)
  · have heq : (16 * (d:ℝ)^4 * 1.18468^d)⁻¹ =
        (2 * (d:ℝ)^3 * 1.18468^d)⁻¹ / (8*(d:ℝ)) := by
      rw [div_eq_mul_inv, ← mul_inv]
      congr 1
      ring
    rw [heq]
    apply retained_polar_lower (by positivity) (by omega : 0 < d-1) (by omega) ht'.le
    obtain ⟨Ω, mΩ, η, prob, w, e, z, F, hw, hb, hz, hi, hmom, iF, hF, htar, harea⟩ := hret
    exact ⟨Ω, mΩ, η, prob, w, e, z, F, hw, hb, hz, hi, hmom, iF, hF,
      fun x hx => hlo d _ _ hd (by linarith only [herr]) (htar x hx), harea⟩

open Metric Bornology BorsukFormal in
/-- All three conclusions, including subexponential multiplicity. -/
theorem theorem15_of_moments {L b : ℝ} (h : ∀ᶠ d in atTop, LatitudeHypotheses d L)
    (hb : 1.18468 < b) {s : ℕ → ℕ}
    (hs : (fun d => Real.log (s d)) =o[atTop] (fun d => (d : ℝ))) :
    ∀ᶠ d : ℕ in atTop,
      (∃ n : ℕ, (n : ℝ) ≤ b ^ d ∧
        ∀ X : Set (EuclideanSpace ℝ (Fin d)), IsBounded X → 0 < diam X → StrictPartition X n) ∧
      (∃ n : ℕ, (n : ℝ) ≤ b ^ d ∧
        ∀ X : Set (EuclideanSpace ℝ (Fin d)), IsBounded X → 0 < diam X →
          StrictMultiCover X (s d) n) ∧
      (∃ n : ℕ, (n : ℝ) ≤ b ^ d ∧
        ∀ X : Set (EuclideanSpace ℝ (Fin d)), IsCompact X → Convex ℝ X →
          HasConstantWidth X → 0 < diam X →
          ∃ w : Fin n → Directions (EuclideanSpace ℝ (Fin d)), ∀ x ∈ frontier X,
            ∃ i, ∃ t : ℝ, 0 < t ∧ x + t • (w i : EuclideanSpace ℝ (Fin d)) ∈ interior X) := by
  obtain ⟨_,hc,hp⟩ := latitude_estimate_of_moments h
  filter_upwards [latitude_partition_rate hc hp hb, latitude_multicover_rate hc hp hb hs,
    latitude_illumination_rate hc hp hb] with d h₁ h₂ h₃
  obtain ⟨n,hn,hX,_⟩ := h₁
  exact ⟨⟨n,hn,hX⟩,h₂,h₃⟩

end BorsukParity
