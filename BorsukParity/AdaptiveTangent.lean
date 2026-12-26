module

public import BorsukParity.NarrowCap
public import BorsukParity.TriangleMesh

@[expose] public section

/-! Affine lower bounds for the cap on an adaptive mesh. At the right
endpoint b/S we round the sine of the cap radius down to r/S. This
reduces both the positive slope magnitude and the endpoint value, so
the resulting line remains a lower bound throughout the interval. -/

namespace BorsukParity.Adaptive

open TrialData.CapArithmetic SphereLaw

/-- Lower tangent for the unnormalized cap at b/S, with scale q/S. -/
noncomputable def tangent (d S q b r k : ℕ) (x : ℝ) : ℝ :=
  ((r:ℝ)/S)^d * (((b:ℝ) - x*S) + b*((factor r S k (d-2):ℝ)/Q)) / q

/-- At a mesh vertex the affine bound is a quotient of natural numbers. -/
theorem tangent_value (d S q b r k x : ℕ) (hS : 0 < S) (hq : 0 < q) (hx : x ≤ b) :
    tangent d S q b r k ((x:ℝ)/S) =
      ((r^d * ((b-x)*Q + b*factor r S k (d-2)) : ℕ) : ℝ) / ((q*S^d*Q : ℕ) : ℝ) := by
  have hQ := Q_pos
  unfold tangent
  push_cast [Nat.cast_sub hx]
  rw [div_pow,div_mul_cancel₀ _ (by positivity : (S:ℝ) ≠ 0)]
  field_simp

private theorem right_tangent {d q x b : ℝ} (hd : 2 ≤ d) (hq : 0 < q)
    (hx : 0 ≤ x) (hb : x ≤ b) :
    balancedCap d 1 (b/q) + (b-x) * ((1+(b/q)^2)^(-d/2) / q) ≤
      balancedCap d 1 (x/q) := by
  have h := polarF_right_tangent hd hq (by norm_num : (0:ℝ) < 2) 0 hx hb
  simp only [meshCap,polarF,meshSlope,div_self (by norm_num : (2:ℝ) ≠ 0),one_mul] at h
  linarith only [h]

/-- The integer square test certifies the lower tangent at every point
between zero and the chosen right endpoint. -/
theorem tangent_valid (d S q b r k : ℕ) (hd : 2 ≤ d) (hS : 0 < S) (hq : 0 < q)
    (hb : 0 < b) (hr : r^2*(q^2+b^2) ≤ S^2*q^2) (x : ℝ) (hx : 0 ≤ x)
    (hxb : x ≤ (b:ℝ)/S) :
    tangent d S q b r k x ≤ balancedCap d 1 (x/((q:ℝ)/S)) := by
  let t := Real.sqrt ((q:ℝ)^2 + (b:ℝ)^2)
  let s := (q:ℝ)/t
  let θ := (b:ℝ)/t
  have ht : 0 < t := by unfold t; positivity
  have ht' : t^2 = (q:ℝ)^2 + (b:ℝ)^2 := Real.sq_sqrt (by positivity)
  have hs : 0 < s := by unfold s; positivity
  have hθ : 0 < θ := by unfold θ; positivity
  have hsq : θ^2 + s^2 = 1 := by
    unfold θ s
    rw [div_pow,div_pow,← add_div,add_comm,← ht',div_self (by positivity)]
  have hratio : θ / s = (b:ℝ)/q := by unfold θ s; field_simp
  have hlow : (r:ℝ)/S ≤ s := by
    unfold s
    rw [div_le_div_iff₀ (by positivity) ht]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,ht',mul_pow,mul_comm ((q:ℝ)^2)]
    exact_mod_cast hr
  have hden : (1+((b:ℝ)/q)^2)^(-(d:ℝ)/2) = s^d := by
    have he : 1+((b:ℝ)/q)^2 = (s⁻¹)^2 := by
      unfold s
      rw [inv_div,div_pow,div_pow,ht']
      field_simp
    rw [he,Real.rpow_div_two_eq_sqrt _ (by positivity),Real.sqrt_sq (by positivity),
      Real.rpow_neg_eq_inv_rpow,inv_inv,Real.rpow_natCast]
  have hend : s^d * b * ((factor r S k (d-2):ℝ)/Q) / q ≤ balancedCap d 1 ((b:ℝ)/q) := by
    have he : ((d-2:ℕ):ℝ)+2 = d := by exact_mod_cast (show d-2+2 = d by omega)
    have h := cap_lower r S k (d-2) (by positivity) hlow hs hθ hsq (by norm_num : (0:ℝ) ≤ 1)
    rw [he,hratio,one_mul] at h
    refine le_trans (le_of_eq ?_) h
    rw [show s^d = s^(d-2+1) * s by rw [← pow_succ,show d-2+1+1 = d by omega]]
    unfold θ s
    have hQ := Q_pos
    field_simp
  have hxb' := (le_div_iff₀ (by positivity : 0 < (S:ℝ))).mp hxb
  have hright := right_tangent (by exact_mod_cast hd : 2 ≤ (d:ℝ))
    (by positivity : 0 < (q:ℝ)) (by positivity : 0 ≤ x*S) hxb'
  rw [hden] at hright
  rw [show x / ((q:ℝ)/S) = x*S/q by field_simp]
  unfold tangent
  have hQ := Q_pos
  have hdiff := sub_nonneg.mpr hxb'
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlow d)
      (add_nonneg hdiff (by positivity))) (by positivity : 0 ≤ (q:ℝ))).trans ?_
  refine (le_of_eq ?_).trans ((add_le_add hend le_rfl).trans hright)
  ring

end BorsukParity.Adaptive
