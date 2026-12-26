module

public import BorsukParity.LightData
public import BorsukParity.TrialBounds

@[expose] public section

namespace BorsukParity.TrialData.LightRow

noncomputable def r (a : LightRow) : ℝ := a.radius / 10^8
noncomputable def p (a : LightRow) : ℝ := a.success / (2*10^50)

/-- Check the radius condition and the floor in the illumination estimate. -/
theorem bounds (a : LightRow) (ha : a ∈ lightRows) :
    0 < a.r ∧ (1+4*a.r)^2 < 2 ∧ 0 ≤ 2*a.p ∧ 2*a.p ≤ 1 ∧
    0 < a.trials ∧ 2*a.trials + ⌊(1+1/(2*a.r))^a.d * (1-2*a.p)^a.trials⌋₊ ≤ a.lights := by
  obtain ⟨hr, hr', hp, ht, hl, h⟩ := lights_valid a ha
  have h₀ : 0 < a.r := by unfold r; positivity
  have h₁ : (1+4*a.r)^2 < 2 := by
    have : ((10:ℝ)^8 + 4*a.radius)^2 < 2*10^16 := by exact_mod_cast hr'
    unfold r
    linarith only [this]
  have he : 2*a.p = a.success / (10:ℝ)^50 := by unfold p; ring
  have hp₀ : 0 ≤ 2*a.p := by rw [he]; positivity
  have hp₁ : 2*a.p ≤ 1 := by
    rw [he, div_le_iff₀ (by norm_num), one_mul]
    exact_mod_cast hp
  refine ⟨h₀,h₁,hp₀,hp₁,ht,?_⟩
  have hx := sub_nonneg.mpr hp₁
  have hf : 1-2*a.p = a.fail / (scale : ℝ) := by
    rw [he]
    exact scaled_failure hp
  have hu := powerUp_bound hx (sub_le_self _ hp₀) hf.le 64 a.trials
  have hh : 1+1/(2*a.r) = ((2:ℝ)*a.radius + 10^8)/(2*a.radius) := by
    unfold r
    field_simp
  rw [Nat.add_comm, ← Nat.le_sub_iff_add_le hl]
  apply Nat.le_of_lt_succ
  rw [Nat.floor_lt (by positivity)]
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (1+1/(2*a.r))^a.d)).trans_lt
  rw [hh, div_pow, div_mul_div_comm, div_lt_iff₀ (by have := scale_pos; positivity),
    Nat.cast_succ, Nat.cast_sub hl]
  have h' := Nat.cast_lt (α := ℝ) |>.mpr h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hl] at h'
  push_cast at h'
  simpa only [Nat.cast_mul, Nat.cast_ofNat, show (10:ℝ)^8 = 100000000 by norm_num] using h'

end BorsukParity.TrialData.LightRow
