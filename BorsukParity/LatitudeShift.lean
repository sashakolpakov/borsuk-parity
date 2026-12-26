module

public import BorsukParity.Latitude
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module

@[expose] public section

/-! The normalized shift in §14. We use the observed h(U) in place
of its mean in the two coordinate targets. The denominator is then exact. -/

open Set Metric
open scoped InnerProductSpace

namespace BorsukParity

local notation "κ" => (0.093 : ℝ)
local notation "τ" => (0.773 : ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U L B : E} {h y ℓ ε : ℝ}

/-- The sample with prescribed first coordinate x. -/
noncomputable def latitudeMix (x : ℝ) (u b : E) : E :=
  x • u + Real.sqrt (1-x^2) • b

private theorem sqrt_diff_bound {x t : ℝ} (hx : |x| ≤ 0.95) (ht : |t| ≤ 0.95) :
    |Real.sqrt (1-x^2) - Real.sqrt (1-t^2)| ≤ 4*|x-t| := by
  have hx' := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have ht' := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
  have hl (z : ℝ) (hz : z^2 ≤ 0.95^2) : 0.3 ≤ Real.sqrt (1-z^2) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hb : |t+x| ≤ 2 := (abs_add_le t x).trans (by linarith)
  have ha := mul_le_mul_of_nonneg_left hb (abs_nonneg (t-x))
  rw [← abs_mul, show (t-x)*(t+x) = Real.sqrt (1-x^2)^2 - Real.sqrt (1-t^2)^2 by
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    ring, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    abs_sub_comm t x] at ha
  have hr : 0.5 ≤ Real.sqrt (1-x^2) + Real.sqrt (1-t^2) := by linarith [hl x hx',hl t ht']
  linarith only [ha, mul_le_mul_of_nonneg_left hr
    (abs_nonneg (Real.sqrt (1-x^2) - Real.sqrt (1-t^2)))]

private theorem mix_dist {x t : ℝ} {V W : E} (hx : |x| ≤ 0.95) (ht : |t| ≤ 0.95)
    (hu : ‖U‖ = 1) (hv : ‖V‖ ≤ 2) :
    dist (latitudeMix x U V) (latitudeMix t U W) ≤ 9*|x-t| + dist V W := by
  have hs : Real.sqrt (1-t^2) ≤ 1 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith [sq_nonneg t]⟩
  have he : latitudeMix x U V - latitudeMix t U W =
      ((x-t) • U + (Real.sqrt (1-x^2) - Real.sqrt (1-t^2)) • V) +
        Real.sqrt (1-t^2) • (V-W) := by
    unfold latitudeMix
    module
  rw [dist_eq_norm, he, dist_eq_norm V W]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, mul_one]
    linarith only [mul_le_mul (sqrt_diff_bound hx ht) hv (norm_nonneg _) (by positivity)]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) hs

noncomputable def latitudeSample (U L B : E) (t : ℝ × ℝ) : E :=
  latitudeMix t.1 U (latitudeMix t.2 L B)

noncomputable def shiftX (h y : ℝ) : ℝ :=
  (-τ - κ*h) / Real.sqrt (latitudeD h y)

noncomputable def shiftY (ℓ : ℝ) : ℝ :=
  (-κ*ℓ) / Real.sqrt (1-τ^2+κ^2*ℓ^2)

private theorem shift_exact (he : ℓ^2 = y^2 - 1 - h^2) (hd : 0 < latitudeD h y)
    (U L B : E) :
    Real.sqrt (latitudeD h y) • latitudeSample U L B (shiftX h y,shiftY ℓ) =
      latitudeMix (-τ) U B - κ • (h • U + ℓ • L) := by
  let D := latitudeD h y
  let Q := 1-τ^2 + κ^2*ℓ^2
  have hq : 0 < Q := add_pos_of_pos_of_nonneg (by norm_num) (by positivity)
  have hd' : 0 < D := hd
  have h1 := (latitude_sampling he).1
  have hx : 1-(shiftX h y)^2 = Q/D := by
    change 1 - ((-τ-κ*h)/Real.sqrt D)^2 = Q/D
    rw [div_pow, Real.sq_sqrt hd'.le, ← div_self hd'.ne', ← sub_div]
    exact congrArg (·/D) h1
  have hy : 1-(shiftY ℓ)^2 = (1-τ^2)/Q := by
    change 1 - ((-κ*ℓ)/Real.sqrt Q)^2 = (1-τ^2)/Q
    rw [div_pow, Real.sq_sqrt hq.le]
    conv_lhs =>
      lhs
      rw [← div_self hq.ne']
    rw [← sub_div]
    unfold Q
    ring
  have hx' : Real.sqrt D * shiftX h y = -τ-κ*h :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr hd').ne'
  have hy' : Real.sqrt Q * shiftY ℓ = -κ*ℓ :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr hq).ne'
  have hmx : Real.sqrt D * Real.sqrt (1-(shiftX h y)^2) = Real.sqrt Q := by
    rw [hx, Real.sqrt_div hq.le, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hd').ne']
  have hmy : Real.sqrt Q * Real.sqrt (1-(shiftY ℓ)^2) = Real.sqrt (1-τ^2) := by
    rw [hy, Real.sqrt_div (by norm_num), mul_div_cancel₀ _ (Real.sqrt_pos.mpr hq).ne']
  unfold latitudeSample latitudeMix
  dsimp only
  rw [smul_add, smul_smul, hx', smul_smul, hmx, smul_add, smul_smul, hy', smul_smul,
    hmy, neg_sq]
  module

variable {r : ℝ}

theorem shift_ranges (hh : h ∈ Icc (0.6:ℝ) 0.7) (hy : y ∈ Icc (1:ℝ) 2)
    (he : ℓ^2 = y^2-1-h^2) :
    1 ≤ latitudeD h y ∧ latitudeH h y ∈ Icc (0:ℝ) 1 ∧ latitudeG h y ∈ Icc (1:ℝ) 2 ∧
      |shiftX h y| ≤ 0.9 ∧ |shiftY ℓ| ≤ 0.5 := by
  have hy' : 1 ≤ y^2 := one_le_pow₀ hy.1
  have hy'' : y^2 ≤ 4 := by nlinarith [hy.1, hy.2]
  have hD : 1 ≤ latitudeD h y := by unfold latitudeD; linarith only [hh.1,hy']
  have hG : latitudeG h y ∈ Icc (1:ℝ) 2 := by
    unfold latitudeG
    constructor <;> linarith only [he, sq_nonneg ℓ, sq_nonneg h, hy'']
  have hH : latitudeH h y ∈ Icc (0:ℝ) 1 := by
    have hh' := mul_le_mul hh.2 hy.2 (by linarith [hy.1]) (by norm_num : (0:ℝ) ≤ 0.7)
    have hpos := mul_nonneg (show 0 ≤ h by linarith [hh.1]) (show 0 ≤ y by linarith [hy.1])
    unfold latitudeH
    constructor <;> linarith only [hh',hpos,hh.1,hh.2]
  refine ⟨hD,hH,hG,?_,?_⟩
  · have hs : 1 ≤ Real.sqrt (latitudeD h y) := Real.one_le_sqrt.mpr hD
    rw [shiftX, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (by linarith),abs_le]
    constructor <;> linarith only [hs,hh.1,hh.2]
  · have hs : 0.6 ≤ Real.sqrt (1-τ^2+κ^2*ℓ^2) :=
      (Real.le_sqrt (by norm_num) (by nlinarith [sq_nonneg ℓ])).mpr (by nlinarith [sq_nonneg ℓ])
    have hℓ : |ℓ| ≤ 2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
      (by rw [sq_abs]; linarith [sq_nonneg h])
    rw [shiftY, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (by linarith),abs_mul,abs_neg,
      abs_of_pos (by norm_num : 0 < κ)]
    linarith only [hs,hℓ]

/-- Moving either extra coordinate by at most r changes the sample by at most 18r. -/
theorem latitude_sample_dist (hU : ‖U‖ = 1) (hL : ‖L‖ = 1) (hB : ‖B‖ = 1)
    {x v : ℝ} (hx : |x| ≤ 0.9) (hv : |v| ≤ 0.5) (hr : r ≤ 0.01)
    {t : ℝ × ℝ} (ht : t ∈ Icc (x-r) (x+r) ×ˢ Icc (v-r) (v+r)) :
    dist (latitudeSample U L B t) (latitudeSample U L B (x,v)) ≤ 18*r := by
  have ht₁ : |t.1-x| ≤ r := abs_le.mpr (by constructor <;> linarith [ht.1.1, ht.1.2])
  have ht₂ : |t.2-v| ≤ r := abs_le.mpr (by constructor <;> linarith [ht.2.1, ht.2.2])
  have h₁ : |t.1| ≤ 0.95 := by linarith only [abs_sub_abs_le_abs_sub t.1 x, hx, ht₁, hr]
  have h₂ : |t.2| ≤ 0.95 := by linarith only [abs_sub_abs_le_abs_sub t.2 v, hv, ht₂, hr]
  have hv' : ‖latitudeMix t.2 L B‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    have hs : Real.sqrt (1-t.2^2) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg t.2]⟩
    rw [norm_smul, norm_smul, hL, hB, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith only [h₂, hs]
  apply (mix_dist h₁ (by linarith only [hx] : |x| ≤ 0.95) hU hv').trans
  have he := mix_dist (W := B) h₂ (by linarith only [hv] : |v| ≤ 0.95) hL (by linarith : ‖B‖ ≤ 2)
  rw [dist_self] at he
  linarith only [ht₁,ht₂,he]

theorem shift_density (hh : h ∈ Icc (0.6:ℝ) 0.7) (hy : y ∈ Icc (1:ℝ) 2)
    (he : ℓ^2 = y^2-1-h^2) (hr : 0 ≤ r) (hr' : r ≤ 0.01) :
    (latitudeG h y + 20*r)⁻¹ ≤ 1 - (|shiftY ℓ| + r)^2 := by
  obtain ⟨_,_,hG,_,hv⟩ := shift_ranges hh hy he
  let G := latitudeG h y
  have hp : 1 ≤ G := hG.1
  have hq : G ≤ 2 := hG.2
  have hp' : 0 < G := by linarith
  have hs : 1-(shiftY ℓ)^2 = G⁻¹ := (latitude_sampling he).2
  have hb : G*(G+20*r) ≤ 10 := by
    nlinarith [mul_le_mul hq (by linarith : G+20*r ≤ 3) (by positivity) (by norm_num : (0:ℝ) ≤ 2)]
  have hi : (G+20*r)⁻¹ ≤ G⁻¹-2*r := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hb hr]
  refine le_trans hi ?_
  rw [← hs, add_sq, sq_abs]
  nlinarith only [mul_le_mul_of_nonneg_right hv hr, mul_le_mul_of_nonneg_right hr' hr,hr]


/-- The contact score is linear in the test vector, with no need to
normalize until after carrying out the shift. -/
noncomputable def slopeAt (p u a : E) := ⟪u,a⟫_ℝ / ⟪p,a⟫_ℝ

private theorem slope_dist {p a T S : E} {r : ℝ} (ha : ‖a‖ = 1)
    (hp : 1/3 ≤ ⟪p,a⟫_ℝ) (hd : dist T S ≤ r) :
    slopeAt p T a ≤ slopeAt p S a + 3*r := by
  rw [← sub_le_iff_le_add', slopeAt, slopeAt, ← sub_div, ← inner_sub_left]
  rw [div_le_iff₀ (by linarith)]
  have hn := real_inner_le_norm (T-S) a
  rw [ha, mul_one, ← dist_eq_norm] at hn
  have hr := dist_nonneg.trans hd
  linarith only [hn,hd,mul_le_mul_of_nonneg_left hp hr]

private theorem shifted_scalar {b i t t₀ : ℝ}
    (hy : y ∈ Icc (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 3) (hε : 0 ≤ ε)
    (hi : 1/2-ε ≤ i) (ht : t ≤ h+2*ε) (ht' : t ≤ b/2 + 6*ε)
    (ht₀ : t₀ ≤ t+27*ε) :
    t₀ - κ * (y*b*i - 1) ≤ latitudeH h y + 34*ε := by
  have hy' : 0 ≤ y := le_trans zero_le_one hy.1
  have hby : 0 ≤ y*b := mul_nonneg hy' hb.1
  have hby' : y*b ≤ 6 := (mul_le_mul hy.2 hb.2 hb.1 (by norm_num)).trans_eq (by norm_num)
  have hprod := (sub_le_sub_left (mul_le_mul_of_nonneg_right hby' hε) (y*b/2))
  have hprod' := mul_le_mul_of_nonneg_left hi hby
  have h1 := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1-κ*y by linarith [hy.2])
  have h2 := mul_le_mul_of_nonneg_left ht' (show 0 ≤ κ*y by positivity)
  unfold latitudeH
  linarith only [h1,h2,hprod,hprod',ht₀,mul_le_mul_of_nonneg_right hy.2 hε,hε]

variable {p a₀ a W : E} {α : ℝ}

/-- Uniform comparison on the whole target rectangle. W is decomposed
along L with coordinate α, so B is the direction of its remaining part. -/
theorem latitude_contact_bound
    (hU : ‖U‖ = 1) (hL : ‖L‖ = 1) (hB : ‖B‖ = 1) (ha : ‖a‖ = 1)
    (hp : 1/3 ≤ ⟪p,a⟫_ℝ) (hi : 1/2-ε ≤ ⟪a₀,a⟫_ℝ)
    (hh : h ∈ Icc (0.6:ℝ) 0.7) (hy : y ∈ Icc (1:ℝ) 2)
    (he : ℓ^2 = y^2-1-h^2) (hv : h • U + ℓ • L = y • a₀ - p)
    (hα : |α| ≤ ε) (hW : W = latitudeMix α L B)
    (hV : slopeAt p (latitudeMix (-τ) U W) a ≤ h + 2*ε)
    (hraw : ⟪latitudeMix (-τ) U W, a⟫_ℝ ≤ 1/2 + 2*ε)
    (hr : r ≤ ε) (hε : ε ≤ 0.001)
    {t : ℝ × ℝ} (ht : t ∈ Icc (shiftX h y-r) (shiftX h y+r) ×ˢ
        Icc (shiftY ℓ-r) (shiftY ℓ+r)) :
    slopeAt p (latitudeSample U L B t) a ≤
      latitudeH h y / Real.sqrt (latitudeD h y) + 88*ε := by
  have hp' : 0 < ⟪p,a⟫_ℝ := by linarith
  have hε' : 0 ≤ ε := (abs_nonneg _).trans hα
  obtain ⟨hD,_,_,hx,hy'⟩ := shift_ranges hh hy he
  have hSD : 1 ≤ Real.sqrt (latitudeD h y) := Real.one_le_sqrt.mpr hD
  let T := latitudeSample U L B (shiftX h y,shiftY ℓ)
  let V := latitudeMix (-τ) U W
  let V₀ := latitudeMix (-τ) U B
  let b := (⟪p,a⟫_ℝ)⁻¹
  have hb : b ∈ Icc (0:ℝ) 3 := by
    refine ⟨inv_nonneg.mpr hp'.le, (inv_le_comm₀ hp' (by norm_num)).mpr ?_⟩
    simpa [one_div] using hp
  have hd := latitude_sample_dist hU hL hB hx hy' (by linarith : r ≤ 0.01) ht
  have hw : dist B W ≤ 9*ε := by
    have hg := mix_dist (W := B) (by linarith : |α| ≤ 0.95) (by norm_num : |(0:ℝ)| ≤ 0.95)
      hL (by linarith : ‖B‖ ≤ 2)
    simp only [sub_zero, dist_self, add_zero, show latitudeMix 0 L B = B by simp [latitudeMix]] at hg
    rw [dist_comm,hW]
    linarith
  have hdist : dist V₀ V ≤ 9*ε := by
    have hg := mix_dist (W := W) (by norm_num : |-τ| ≤ 0.95) (by norm_num : |-τ| ≤ 0.95)
      hU (by linarith : ‖B‖ ≤ 2)
    simpa [V₀,V] using hg.trans (add_le_add_right hw _)
  change ⟪V,a⟫_ℝ ≤ 1/2+2*ε at hraw
  change slopeAt p V a ≤ h + 2*ε at hV
  have hraw' : slopeAt p V a ≤ b/2 + 6*ε := by
    rw [slopeAt, div_eq_mul_inv]
    change ⟪V,a⟫_ℝ * b ≤ b/2 + 6*ε
    linarith only [mul_le_mul_of_nonneg_right hraw hb.1, mul_le_mul_of_nonneg_right hb.2 hε']
  have hs : slopeAt p V₀ a - κ * (y*b*⟪a₀,a⟫_ℝ-1) ≤ latitudeH h y + 34*ε :=
    shifted_scalar (t₀ := slopeAt p V₀ a) hy hb hε' hi hV hraw' (by linarith only [slope_dist ha hp hdist])
  have heq : Real.sqrt (latitudeD h y) * slopeAt p T a =
      slopeAt p V₀ a - κ * (y*b*⟪a₀,a⟫_ℝ-1) := by
    unfold slopeAt b T V₀
    rw [← mul_div_assoc, ← real_inner_smul_left, shift_exact he (by linarith), hv,
      inner_sub_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left]
    field_simp
  have ht₀ : slopeAt p T a ≤ latitudeH h y / Real.sqrt (latitudeD h y) + 34*ε := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (by linarith)]
    linarith only [heq, hs, mul_le_mul_of_nonneg_right hSD hε']
  have herr : slopeAt p (latitudeSample U L B t) a ≤ slopeAt p T a + 3*(18*r) :=
    slope_dist ha hp hd
  linarith only [herr,ht₀,hr]

end BorsukParity
