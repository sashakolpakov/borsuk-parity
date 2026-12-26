module

public import BorsukParity.SphereMoment
public import BorsukParity.TrialBounds
public import BorsukParity.CapArithmetic

@[expose] public section

/-! Verification of the narrow cap areas. A lower bound for 2 / mass d
is propagated in steps of two. The cap recurrence has a positive remainder,
so truncating the expansion and rounding down are both safe. -/

open Set Metric Bornology MeasureTheory BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity.TrialData

open SphereLaw

theorem row_dim (a : Row) (ha : a ∈ rows) : 2 ≤ a.d := by
  have : ∀ b ∈ rows, 2 ≤ b.d := by decide +kernel
  exact this a ha

namespace CapArithmetic

private theorem floor_div (a b : ℕ) (hb : 0 < (b:ℝ)) :
    ((a / b : ℕ) : ℝ) ≤ (a:ℝ) / b := by
  rw [le_div_iff₀ hb]
  exact_mod_cast Nat.div_mul_le_self a b

theorem normal_bound (n : ℕ) : (normal n:ℝ)/Q ≤ 2 / mass ((n:ℝ)+2) := by
  have hQ := Q_pos
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · rw [Nat.cast_zero, zero_add, mass_two, show normal 0 = 2*Q*10^45 / p by rfl]
      have hp : 0 < (p:ℝ) := by unfold p; positivity
      refine (div_le_div_of_nonneg_right (floor_div _ _ hp) hQ.le).trans ?_
      push_cast
      calc
        _ = 2 / ((p:ℝ)/10^45) := by field_simp; norm_num
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) Real.pi_pos pi_bound.le
    · rw [Nat.cast_one, show (1:ℝ)+2 = 3 by norm_num, mass_three, show normal 1 = Q by rfl, div_self hQ.ne']
      norm_num
    · have ih := ih n (by omega)
      change (normal (n+2):ℝ)/Q ≤ 2 / mass (((n+2:ℕ):ℝ)+2)
      rw [show normal (n+2) = normal n * (n+2) / (n+1) by rfl, Nat.cast_add, Nat.cast_ofNat]
      refine (div_le_div_of_nonneg_right (floor_div _ (n+1) (by positivity)) hQ.le).trans ?_
      push_cast
      have hd : 2 ≤ (n:ℝ)+2 := by simp
      have h₀ := (mass_bounds hd).1
      have h₁ := (mass_bounds (show 2 ≤ (n:ℝ)+2+2 by linarith)).1
      calc
        _ = (normal n:ℝ) / Q * (((n:ℝ)+2)/(n+1)) := by ring
        _ ≤ (2 / mass ((n:ℝ)+2)) * (((n:ℝ)+2)/(n+1)) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
        _ = _ := by field_simp; linarith only [mass_step hd]

private theorem factor_step (a b k n : ℕ) (hb : 0 < (b:ℝ)) :
    ((n:ℝ)+1) * (factor a b (k+1) n / (Q:ℝ)) ≤
      1 + ((n:ℝ)+2) * (a/(b:ℝ))^2 * (factor a b k (n+2) / (Q:ℝ)) := by
  have hQ := Q_pos
  have hb' : 0 < b := Nat.cast_pos.mp hb
  rw [factor]
  apply (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (floor_div _ ((n+1)*b^2) (by positivity)) hQ.le) (by positivity)).trans
  push_cast
  apply le_of_eq
  field_simp

private theorem density_pow {r θ : ℝ} (hr : 0 < r) (h : θ^2 + r^2 = 1) (n : ℕ) :
    (1+(θ/r)^2)^(-((n:ℝ)+2)/2) = r^(n+2) := by
  have hs : 1+(θ/r)^2 = (r⁻¹)^2 := by field_simp; linarith only [h]
  rw [hs, Real.rpow_div_two_eq_sqrt _ (by positivity),
    Real.sqrt_sq (by positivity), Real.rpow_neg_eq_inv_rpow, inv_inv,
    show (n:ℝ)+2 = ((n+2:ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast]

theorem cap_lower (a b k n : ℕ) {r θ K : ℝ} (hb : 0 < (b:ℝ)) (hra : a/(b:ℝ) ≤ r)
    (hr : 0 < r) (hθ : 0 < θ) (h : θ^2 + r^2 = 1) (hK : 0 ≤ K) :
    K * θ * r^(n+1) * (factor a b k n / (Q:ℝ)) ≤
      balancedCap ((n:ℝ)+2) K (θ/r) := by
  induction k generalizing n with
  | zero => simpa [factor] using balancedCap_nonneg (d := (n:ℝ)+2) hK (θ/r)
  | succ k ih =>
    have hcap := cap_step (show 2 ≤ (n:ℝ)+2 by simp) K (θ/r)
    rw [density_pow hr h, show K * (θ/r) * r^(n+2) = K * θ * r^(n+1) by
      rw [pow_succ r (n+1)]; field_simp] at hcap
    have hf := (factor_step a b k n hb).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hra 2) (by positivity))
        (by positivity)))
    have hi := ih (n+2)
    rw [Nat.cast_add, Nat.cast_ofNat, show n+2+1 = n+1+2 by omega, pow_add r (n+1)] at hi
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ)+1)).mp
    linarith only [hcap, mul_le_mul_of_nonneg_left hf
      (by positivity : 0 ≤ K * θ * r^(n+1)),
      mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (n:ℝ)+2)]

theorem row_bound (r : Row) (hd : 2 ≤ r.d) (hr : 0 < r.radiusReal)
    (hc : check r) {θ : ℝ} (hθ : 0 < θ) (h : θ^2 + r.radiusReal^2 = 1) :
    r.capReal ≤ balancedCap r.d (2 / mass r.d) (θ / r.radiusReal) := by
  let n := r.d-2
  have he : (r.d:ℝ) = (n:ℝ)+2 := by exact_mod_cast (show r.d = n+2 by unfold n; omega)
  have hQ := Q_pos
  have hs := scale_pos
  have hlo : (height r.radius:ℝ)/Q ≤ θ := by
    have ht := Nat.cast_le (α := ℝ) |>.mpr hc.1
    push_cast at ht
    apply (sq_le_sq₀ (by positivity) hθ.le).mp
    unfold Row.radiusReal at h
    field_simp
    linarith only [ht, congrArg (fun x => x * (Q:ℝ)^2) h]
  have hc' : r.capReal ≤ (normal n / (Q:ℝ)) * (height r.radius / (Q:ℝ)) *
      r.radiusReal^(n+1) * (factor r.radius (10^8) 14 n / (Q:ℝ)) := by
    have ht := Nat.cast_le (α := ℝ) |>.mpr hc.2
    push_cast at ht
    unfold Row.capReal Row.radiusReal
    rw [div_pow]
    field_simp
    norm_num only [show (10:ℝ)^8 = 100000000 by norm_num]
    exact ht
  rw [he]
  have hK := normal_bound n
  exact hc'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hK hlo (by positivity) ((by positivity : 0 ≤ (normal n:ℝ)/Q).trans hK))
    (by positivity)) (by positivity)).trans
      (cap_lower r.radius (10^8) 14 n (by positivity) (by norm_num [Row.radiusReal]) hr hθ h ((by positivity : 0 ≤ (normal n:ℝ)/Q).trans hK)))

end CapArithmetic

theorem narrow_cap (a : Row) (ha : a ∈ rows) {θ : ℝ}
    (hθ : 0 < θ) (hr : θ^2 + a.radiusReal^2 = 1) :
    a.capReal ≤ balancedCap a.d (2 / mass a.d) (θ / a.radiusReal) := by
  have h := (all_valid a ha).2.1
  exact CapArithmetic.row_bound a (row_dim a ha) (by unfold Row.radiusReal; positivity)
    (CapArithmetic.all_checked a ha) hθ hr

theorem multi_narrow_cap (a : Multiple) (ha : a ∈ multiRows) {θ : ℝ}
    (hθ : 0 < θ) (hr : θ^2 + a.row.radiusReal^2 = 1) :
    a.row.capReal ≤ balancedCap a.row.d (2 / mass a.row.d) (θ / a.row.radiusReal) := by
  have h : ∀ a ∈ multiRows, 2 ≤ a.row.d ∧ 0 < a.row.radius := by decide +kernel
  obtain ⟨hd,hp⟩ := h a ha
  exact CapArithmetic.row_bound a.row hd (by unfold Row.radiusReal; positivity)
    (CapArithmetic.multi_checked a ha) hθ hr

end BorsukParity.TrialData
