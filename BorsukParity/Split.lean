module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Section 13. Conditional on i hits, the probability of fewer than s
hits on *both* sides is greatest for a fair split. We differentiate the
Bernoulli expectation before expanding it. Only the two boundary counts
contribute to the derivative. -/

open Set Finset

namespace BorsukParity.Multi

noncomputable section

abbrev Payoff := ℕ → ℕ → ℝ
def left (f : Payoff) : Payoff := fun a b => f (a+1) b
def right (f : Payoff) : Payoff := fun a b => f a (b+1)

def toss (p : ℝ) : ℕ → Payoff → ℝ
  | 0, f => f 0 0
  | n+1, f => p * toss p n (left f) + (1-p) * toss p n (right f)

def mass (p : ℝ) (n k : ℕ) : ℝ := n.choose k * p^k * (1-p)^(n-k)

variable {p : ℝ} {n k s : ℕ} {f g : Payoff}

theorem toss_congr (p : ℝ) (h : ∀ a b, a+b=n → f a b = g a b) :
    toss p n f = toss p n g := by
  induction n generalizing f g with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    rw [toss, toss, ih (f := left f) (g := left g) (fun a b he => h _ _ (by omega)),
      ih (f := right f) (g := right g) (fun a b he => h _ _ (by omega))]

theorem toss_mono (hp : p ∈ Icc (0:ℝ) 1) (n : ℕ) (h : ∀ a b, f a b ≤ g a b) :
    toss p n f ≤ toss p n g := by
  induction n generalizing f g with
  | zero => exact h _ _
  | succ n ih =>
    rw [toss, toss]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun _ _ => h _ _)) hp.1)
      (mul_le_mul_of_nonneg_left (ih (fun _ _ => h _ _)) (sub_nonneg.mpr hp.2))

theorem toss_sub (p : ℝ) (n : ℕ) (f g : Payoff) :
    toss p n (fun a b => f a b - g a b) = toss p n f - toss p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [toss, toss, toss, show left (fun a b => f a b - g a b) =
      (fun a b => left f a b - left g a b) from rfl, ih,
      show right (fun a b => f a b - g a b) = (fun a b => right f a b - right g a b) from rfl, ih]
    ring

theorem toss_swap (p : ℝ) (n : ℕ) (f : Payoff) :
    toss p n (fun a b => f b a) = toss (1-p) n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [toss, toss, show left (fun a b => f b a) = (fun a b => right f b a) from rfl,
      show right (fun a b => f b a) = (fun a b => left f b a) from rfl, ih, ih]
    ring

theorem mass_nonneg (hp : p ∈ Icc (0:ℝ) 1) (n k : ℕ) : 0 ≤ mass p n k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
    (pow_nonneg (sub_nonneg.mpr hp.2) _)

private theorem mass_rec (p : ℝ) (n k : ℕ) :
    mass p (n+1) (k+1) = p * mass p n k + (1-p) * mass p n (k+1) := by
  unfold mass
  rw [Nat.choose_succ_succ', Nat.cast_add, Nat.succ_sub_succ_eq_sub]
  by_cases h : k < n
  · rw [show n-k = n-(k+1)+1 by omega, pow_succ (1-p), pow_succ p]
    ring
  · rw [Nat.choose_eq_zero_of_lt (show n < k+1 by omega), Nat.cast_zero, pow_succ p]
    ring

theorem toss_point (p : ℝ) (n k : ℕ) (x : ℝ) :
    toss p n (fun a _ => if a=k then x else 0) = mass p n k * x := by
  induction n generalizing k with
  | zero =>
    cases k
    · simp [toss, mass]
    · simp [toss, mass]
  | succ n ih =>
    rw [toss]
    cases k with
    | zero =>
      have hz : toss p n (left (fun a _ => if a=0 then x else 0)) = 0 := by
        have h' := toss_congr (n := n) (f := left (fun a _ => if a=0 then x else 0))
          (g := fun a _ => if a=n+1 then x else 0) p (by
            intro a b hab
            simp [left, show a ≠ n+1 by omega])
        rw [h', ih]
        simp [mass]
      rw [hz, show right (fun a _ => if a=0 then x else 0) =
        (fun a _ => if a=0 then x else 0) from rfl, ih]
      simp only [mass, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_succ]
      ring
    | succ k =>
      unfold left right
      simp only [Nat.succ_inj, ih, mass_rec]
      ring

theorem toss_sum (p : ℝ) (n : ℕ) {ι : Type*} (S : Finset ι) (F : ι → Payoff) :
    toss p n (fun a b => ∑ i ∈ S, F i a b) = ∑ i ∈ S, toss p n (F i) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [toss]
    change p * toss p n (fun a b => ∑ i ∈ S, left (F i) a b) +
      (1-p) * toss p n (fun a b => ∑ i ∈ S, right (F i) a b) = _
    rw [ih, ih, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => rfl

theorem toss_range (p : ℝ) (n j : ℕ) (F : ℕ → ℝ) :
    toss p n (fun a _ => if a ≤ j then F a else 0) =
      ∑ i ∈ range (j+1), mass p n i * F i := by
  let G (i : ℕ) : Payoff := fun a _ => if a=i then F i else 0
  have he (a b : ℕ) : (if a ≤ j then F a else 0) = ∑ i ∈ range (j+1), G i a b := by
    simp [G]
  rw [toss_congr (g := fun a b => ∑ i ∈ range (j+1), G i a b) p (fun a b _ => he a b),
    toss_sum]
  exact sum_congr rfl fun i _ => toss_point _ _ _ _


theorem toss_deriv (p : ℝ) (n : ℕ) (f : Payoff) :
    HasDerivAt (fun t => toss t (n+1) f)
      (((n:ℝ)+1) * (toss p n (left f) - toss p n (right f))) p := by
  induction n generalizing f with
  | zero =>
    have h := ((hasDerivAt_id' p).mul_const (left f 0 0)).add
      (((hasDerivAt_id' p).const_sub 1).mul_const (right f 0 0))
    convert h using 1
    · rfl
    simp only [toss, Nat.cast_zero]
    ring
  | succ n ih =>
    have h := ((hasDerivAt_id' p).mul (ih (left f))).add
      (((hasDerivAt_id' p).const_sub 1).mul (ih (right f)))
    convert h using 1
    · rfl
    simp only [Nat.cast_succ, toss, show left (right f) = right (left f) from rfl]
    ring

def window (s : ℕ) : Payoff := fun a b => if a < s ∧ b < s then 1 else 0

def splitMass (s n : ℕ) (p : ℝ) : ℝ := toss p n (window s)

private theorem toss_loss (hs : 0 < s) (hn : n < 2*s-1) (p : ℝ) :
    toss p n (left (window s)) = splitMass s n p - mass p n (s-1) ∧
    toss p n (right (window s)) = splitMass s n p - mass (1-p) n (s-1) := by
  have hleft (t : ℝ) :
      toss t n (left (window s)) = splitMass s n t - mass t n (s-1) := by
    have h := toss_sub t n (window s) (fun a _ => if a=s-1 then 1 else 0)
    rw [toss_point, mul_one] at h
    refine Eq.trans (toss_congr t ?_) h
    intro a b he
    simp only [left, window]
    split_ifs <;> norm_num <;> omega
  refine ⟨hleft p, ?_⟩
  have hswap : splitMass s n (1-p) = splitMass s n p := by
    unfold splitMass
    rw [← toss_swap]
    apply toss_congr
    intro a b _
    simp [window, and_comm]
  rw [← hswap, ← hleft, ← toss_swap]
  apply toss_congr
  intro a b _
  simp [window, left, right, and_comm]

theorem split_half_succ (hs : 0 < s) (hn : n < 2*s-1) :
    splitMass s (n+1) (1/2) = splitMass s n (1/2) - mass (1/2) n (s-1) := by
  obtain ⟨hl, hr⟩ := toss_loss hs hn (1/2)
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at hr
  rw [splitMass, toss, hl, hr]
  ring

private theorem split_mono (hs : 0 < s) (hn : n < 2*s-1) :
    MonotoneOn (splitMass s (n+1)) (Icc 0 (1/2)) := by
  have hd (x : ℝ) : HasDerivAt (splitMass s (n+1))
      (((n:ℝ)+1) * (mass (1-x) n (s-1) - mass x n (s-1))) x := by
    obtain ⟨hl, hr⟩ := toss_loss hs hn x
    convert toss_deriv x n (window s) using 1
    · rfl
    rw [hl, hr]
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).hasDerivWithinAt)
  intro x hx
  obtain ⟨hx₀, hx₁⟩ := interior_subset hx
  apply mul_nonneg (by positivity)
  apply sub_nonneg.mpr
  have hx' : x ≤ 1-x := by linarith
  have hy : 0 ≤ 1-x := hx₀.trans hx'
  have h : n-(s-1) ≤ s-1 := by omega
  have hh := pow_le_pow_left₀ hx₀ hx' (s-1-(n-(s-1)))
  have hm := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ (n.choose (s-1):ℝ) * x^(n-(s-1)) * (1-x)^(n-(s-1)))
  unfold mass
  rw [sub_sub_cancel]
  conv_lhs => arg 1; arg 2; rw [← Nat.add_sub_of_le h, pow_add]
  conv_rhs => arg 1; arg 2; rw [← Nat.add_sub_of_le h, pow_add]
  linarith only [hm]

/-- For any bias p, the fair coin maximizes the chance that neither
side has reached s. This includes all levels used in the table. -/
theorem split_le_half (hs : 0 < s) (hn : n ≤ 2*s-2) (hp : p ∈ Icc (0:ℝ) 1) :
    splitMass s n p ≤ splitMass s n (1/2) := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    have h := split_mono (n := n) hs (by omega)
    rcases le_total p (1/2) with hl | hl
    · exact h ⟨hp.1, hl⟩ ⟨by norm_num, le_rfl⟩ hl
    have hs' : splitMass s (n+1) p = splitMass s (n+1) (1-p) := by
      unfold splitMass
      rw [← toss_swap]
      apply toss_congr
      intro a b _
      simp [window, and_comm]
    rw [hs']
    exact h ⟨sub_nonneg.mpr hp.2, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)

end
end BorsukParity.Multi
