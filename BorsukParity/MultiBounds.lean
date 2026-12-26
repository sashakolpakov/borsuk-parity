module

public import BorsukParity.MultiData
public import BorsukParity.Split
public import BorsukParity.TrialBounds
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! From the real binomial probabilities of §13 to an integer cost
certificate. The running bound includes the truncated last level and
the rank cutoff for unpaired chords. -/

open Finset Set

namespace BorsukParity
noncomputable section

namespace Multi

def tailBound (n s : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, mass p n i * splitMass s i (1/2)

def charge (D : ℕ) (u : ℝ) : ℝ := min u ((u+D)/2)

def budget (n s D : ℕ) (p C : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, charge D (tailBound n s p (j+1) / C)

theorem split_nonneg (s i : ℕ) : 0 ≤ splitMass s i (1/2) := by
  have he : toss (1/2) i (fun _ _ => 0) = 0 := by
    simpa using toss_point (1/2) i 0 0
  rw [← he]
  exact toss_mono (by constructor <;> norm_num) i (by intro a b; unfold window; split <;> norm_num)

/-- The ratio identity holds also just beyond the support of the binomial. -/
theorem mass_ratio (p : ℝ) (n i : ℕ) :
    mass p n (i+1) * ((i+1:ℕ) * (1-p)) = mass p n i * ((↑(n-i) : ℝ)*p) := by
  by_cases h : i < n
  · have he := congrArg (fun m : ℕ => (m:ℝ)) (Nat.choose_succ_right_eq n i)
    simp only [Nat.cast_mul] at he
    unfold mass
    rw [show n-i = n-(i+1)+1 by omega, pow_succ (1-p)]
    rw [pow_succ p, ← show n-i = n-(i+1)+1 by omega]
    linear_combination (p^i * (1-p)^(n-(i+1)) * (1-p) * p) * he
  · simp [mass, Nat.choose_eq_zero_of_lt (show n < i+1 by omega), Nat.sub_eq_zero_of_le (le_of_not_gt h)]

end Multi

namespace TrialData

open Multi

private theorem round_div {x : ℝ} {a b : ℕ} (hb : 0 < b) (h : x * b ≤ (a:ℝ)) :
    x ≤ (↑(a/b+1) : ℝ) := by
  have hn : a < (a/b+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  exact (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hb : 0 < (b:ℝ))).mp
    (h.trans (by exact_mod_cast hn.le))

variable {r : Row} {s i : ℕ}

private theorem next_mass (hp : r.success < 10^50) {u : ℕ}
    (hu : mass r.successReal r.trials i * scale ≤ u) :
    mass r.successReal r.trials (i+1) * scale ≤
      (↑(u*((r.trials-i)*r.success) / ((i+1)*(10^50-r.success)) + 1 : ℕ) : ℝ) := by
  apply round_div (Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt hp))
  have hz : ((10^50-r.success : ℕ) : ℝ) = (1-r.successReal)*10^50 := by
    rw [Nat.cast_sub hp.le, Row.successReal]
    push_cast
    ring
  have he : (r.success:ℝ) = r.successReal * 10^50 := by
    rw [Row.successReal, div_mul_cancel₀ _ (by positivity)]
  rw [Nat.cast_mul, hz, Nat.cast_mul, Nat.cast_mul, he]
  have h := mass_ratio r.successReal r.trials i
  have hn : 0 ≤ r.successReal := by unfold Row.successReal; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ (↑(r.trials-i):ℝ) * (r.successReal * 10^50)))
  exact le_of_eq (by linear_combination ((scale:ℝ)*10^50) * h)

private theorem next_split (hs : 0 < s) (hi : i < 2*s-1) {u : ℕ}
    (hu : splitMass s i (1/2) * 2^i = u) :
    splitMass s (i+1) (1/2) * 2^(i+1) = (↑(2*(u - edge i (s-1))) : ℝ) := by
  have he : mass (1/2) i (s-1) * 2^i = (i.choose (s-1):ℝ) := by
    by_cases hl : s-1 ≤ i
    · unfold mass
      rw [show (1:ℝ)-1/2 = 1/2 by norm_num, mul_assoc (i.choose (s-1):ℝ),
        ← pow_add, Nat.add_sub_of_le hl, mul_assoc, ← mul_pow]
      norm_num
    · simp [mass, Nat.choose_eq_zero_of_lt (lt_of_not_ge hl)]
  have ht : splitMass s (i+1) (1/2) * 2^(i+1) = 2*((u:ℝ)-i.choose (s-1)) := by
    rw [split_half_succ hs hi, pow_succ, ← mul_assoc, sub_mul, hu, he, mul_comm]
  have hpos : (0:ℝ) ≤ splitMass s (i+1) (1/2) * 2^(i+1) :=
    mul_nonneg (split_nonneg _ _) (by positivity)
  have hl : (i.choose (s-1):ℝ) ≤ u := by linarith
  rw [edge_eq, Nat.cast_mul, Nat.cast_sub (by exact_mod_cast hl), Nat.cast_ofNat, ht]

/-- At step k, the cost field bounds the first k levels, the other
three fields supply the input for level k. -/
private theorem invariant (hs : 0 < s) (hp : r.success < 10^50)
    (hc : 0 < r.cap) (k : ℕ) (hk : k ≤ 2*s-1) :
    let v := run r s k
    mass r.successReal r.trials k * scale ≤ v.prob ∧
    splitMass s k (1/2) * 2^k = v.splits ∧
    tailBound r.trials s r.successReal k * scale ≤ v.bad ∧
    budget r.trials s r.singles r.successReal r.capReal k * (2*r.cap) ≤ v.cost := by
  have hz := scale_pos
  have hp' : r.successReal ∈ Icc (0:ℝ) 1 := by
    constructor
    · unfold Row.successReal; positivity
    · rw [Row.successReal, div_le_iff₀ (by norm_num), one_mul]
      exact_mod_cast hp.le
  induction k with
  | zero =>
    have hh : 1-r.successReal = r.fail / (scale:ℝ) := scaled_failure hp.le
    have h := powerUp_bound (sub_nonneg.mpr hp'.2) (sub_le_self _ hp'.1) hh.le 64 r.trials
    rw [le_div_iff₀ hz] at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [mass, Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero,
        one_mul, run] using h
    · simp [run, splitMass, toss, window, hs]
    · simp only [run, tailBound, range_zero, sum_empty, zero_mul, Nat.cast_zero, le_refl]
    · simp only [run, budget, range_zero, sum_empty, zero_mul, Nat.cast_zero, le_refl]
  | succ k ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (by omega)
    let v := run r s k
    let b := v.bad + (v.prob * v.splits / 2^k + 1)
    have hm : mass r.successReal r.trials k * splitMass s k (1/2) * scale ≤
        (↑(v.prob*v.splits/2^k+1 : ℕ) : ℝ) := by
      apply round_div (by positivity)
      rw [Nat.cast_mul, show (v.splits:ℝ) = _ from h₂.symm, Nat.cast_pow, Nat.cast_ofNat]
      have hn := mul_le_mul_of_nonneg_right h₁
        (mul_nonneg (split_nonneg s k) (by positivity : (0:ℝ) ≤ 2^k))
      apply le_trans _ hn
      exact le_of_eq (by ring)
    have hb : tailBound r.trials s r.successReal (k+1) * scale ≤ b := by
      rw [tailBound, sum_range_succ, add_mul, show (b:ℝ) = _ from Nat.cast_add _ _]
      exact add_le_add h₃ hm
    refine ⟨next_mass hp h₁, next_split hs hk h₂, hb, ?_⟩
    let u := tailBound r.trials s r.successReal (k+1) / r.capReal
    have he : u * r.cap ≤ (b:ℝ) := by
      unfold u Row.capReal
      rw [div_div_eq_mul_div, div_mul_cancel₀ _ (by positivity)]
      exact hb
    have hcharge : charge r.singles u * (2*r.cap) ≤
        (↑(min (2*b) (b+r.singles*r.cap)) : ℝ) := by
      rw [Nat.cast_min, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      have hc' : (0:ℝ) ≤ r.cap := Nat.cast_nonneg _
      unfold charge
      exact le_min (by linarith only [he, mul_le_mul_of_nonneg_right (min_le_left u ((u+r.singles)/2)) hc'])
        (by linarith only [he, mul_le_mul_of_nonneg_right (min_le_right u ((u+r.singles)/2)) hc'])
    rw [budget, sum_range_succ, add_mul, run, advance]
    dsimp only
    rw [Nat.cast_add]
    exact add_le_add h₄ hcharge

theorem Multiple.budget_bound (a : Multiple) (hv : a.valid) :
    budget a.row.trials a.s a.row.singles a.row.successReal a.row.capReal (2*a.s-1) <
      (a.row.packed:ℝ)+1 := by
  obtain ⟨hs, _, _, _, _, hp, hc, _, _, hb, _⟩ := hv
  have hi := (invariant hs hp hc (2*a.s-1) le_rfl).2.2.2
  apply (mul_lt_mul_iff_left₀ (by positivity : (0:ℝ) < 2*a.row.cap)).mp
  exact hi.trans_lt (by exact_mod_cast hb)

end TrialData
end
end BorsukParity
