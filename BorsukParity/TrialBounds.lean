module

public import BorsukParity.TrialData
public import BorsukParity.PairedCover

@[expose] public section

/-! Numerical specialization of the paired selection theorem. The cap
and trial inputs are stated as rational lower bounds. All subsequent
rounding, including exponentiation, is checked in the kernel. -/

open Metric Set Bornology MeasureTheory BorsukFormal

namespace BorsukParity.TrialData

theorem scale_pos : 0 < (scale : ℝ) := by
  exact_mod_cast (show 0 < scale by decide +kernel)

private theorem mulUp_bound {x y : ℝ} {a b : ℕ}
    (hy : 0 ≤ y) (ha : x ≤ a / (scale : ℝ)) (hb : y ≤ b / (scale : ℝ)) :
    x*y ≤ mulUp a b / (scale : ℝ) := by
  have hz := scale_pos
  have hn : a*b ≤ mulUp a b * scale := by
    have h : 0 < scale := by decide +kernel
    exact le_of_lt ((Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self (a*b/scale)))
  apply (mul_le_mul ha hb hy (by positivity)).trans
  rw [div_mul_div_comm, ← div_div]
  apply div_le_div_of_nonneg_right _ hz.le
  exact (div_le_iff₀ hz).mpr (by exact_mod_cast hn)

/-- The fuel affects the sharpness of the bound only. -/
theorem powerUp_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {a : ℕ}
    (ha : x ≤ a / (scale : ℝ)) (k n : ℕ) : x^n ≤ powerUp a k n / (scale : ℝ) := by
  have trivial_bound (m : ℕ) : x^m ≤ (scale : ℝ) / scale := by
    rw [div_self scale_pos.ne']
    exact pow_le_one₀ hx hx'
  induction k generalizing n with
  | zero => exact trivial_bound n
  | succ k ih =>
    rw [powerUp]
    split
    · exact trivial_bound n
    have hs := mulUp_bound (pow_nonneg hx (n/2)) (ih (n/2)) (ih (n/2))
    rw [← sq, ← pow_mul] at hs
    dsimp only
    split
    · exact (congrArg (fun i : ℕ => x^i) (show n = n/2*2 by omega)).le.trans hs
    · have ht := mulUp_bound hx hs ha
      rw [← pow_succ] at ht
      exact (congrArg (fun i : ℕ => x^i) (show n = n/2*2+1 by omega)).le.trans ht

theorem scaled_failure {b : ℕ} (hb : b ≤ 10^50) :
    1-(b:ℝ)/10^50 = (failNum b : ℝ) / scale := by
  rw [failNum, Nat.cast_mul, Nat.cast_sub hb, show scale = 10^50 * 10^910 by decide +kernel]
  rw [Nat.cast_mul, mul_div_mul_right _ _ (by positivity)]
  push_cast
  ring

namespace Row

noncomputable def radiusReal (r : Row) : ℝ := r.radius / 10^8
noncomputable def successReal (r : Row) : ℝ := r.success / 10^50
noncomputable def capReal (r : Row) : ℝ := r.cap / (scale : ℝ)

variable {r : Row}

private theorem trial_bound (hv : r.valid) :
    0 ≤ r.successReal ∧ r.successReal ≤ 1 ∧ 0 < r.capReal ∧
    ⌊(1-r.successReal)^r.trials / r.capReal⌋₊ ≤ r.packed := by
  obtain ⟨_, _, _, hp, hC, _, _, hu, _⟩ := hv
  have hz := scale_pos
  have h₀ : 0 ≤ r.successReal := by unfold successReal; positivity
  have h₁ : r.successReal ≤ 1 := by
    rw [successReal, div_le_iff₀ (by norm_num), one_mul]
    exact_mod_cast hp
  have hc : 0 < r.capReal := by unfold capReal; positivity
  refine ⟨h₀, h₁, hc, ?_⟩
  have he : 1-r.successReal = r.fail / (scale : ℝ) := scaled_failure hp
  have hx := sub_nonneg.mpr h₁
  apply Nat.le_of_lt_succ
  rw [Nat.floor_lt (by positivity), div_lt_iff₀ hc]
  apply (powerUp_bound hx (sub_le_self _ h₀) he.le 64 r.trials).trans_lt
  rw [capReal, ← mul_div_assoc]
  apply (div_lt_div_iff_of_pos_right hz).mpr
  exact_mod_cast hu

theorem rank_bound (hr : 0 < r.radius) (hr' : 4*r.radius < 10^8)
    (hn : r.d*r.num < r.den)
    (hd : (r.d+1)*r.den < 2*(r.singles+1)*(r.den-r.d*r.num)) :
    0 < r.radiusReal ∧ r.radiusReal < 1/4 ∧
    r.d * repairDelta r.radiusReal < 1 ∧ unpairedLimit r.d r.radiusReal ≤ r.singles := by
  have h₀ : 0 < r.radiusReal := by unfold radiusReal; positivity
  have h₁ : r.radiusReal < 1/4 := by
    have hl : (4:ℝ)*r.radius < 10^8 := by exact_mod_cast hr'
    unfold radiusReal
    linarith
  have hs : r.side ≤ 10^16 := by
    exact Nat.pow_le_pow_left (Nat.sub_le (10^8) (4*r.radius)) 2
  have he : (r.side : ℝ) = 10^16 * (1-4*r.radiusReal)^2 := by
    rw [side, Nat.cast_pow, Nat.cast_sub hr'.le, radiusReal]
    push_cast
    ring
  have hden : (0:ℝ) < r.den := by exact_mod_cast (Nat.zero_le _).trans_lt hn
  have ha : 0 < 1-4*r.radiusReal := by linarith
  have heq : repairDelta r.radiusReal = r.num / (r.den : ℝ) := by
    rw [num, den, Nat.cast_pow, Nat.cast_sub hs]
    push_cast
    rw [he]
    unfold repairDelta
    dsimp only
    field_simp
    ring
  have hδ : r.d * repairDelta r.radiusReal < 1 := by
    rw [heq, ← mul_div_assoc, div_lt_iff₀ hden, one_mul]
    exact_mod_cast hn
  refine ⟨h₀, h₁, hδ, Nat.le_of_lt_succ ?_⟩
  have ht := sub_pos.mpr hδ
  rw [unpairedLimit, Nat.floor_lt (by positivity), div_lt_iff₀ (by positivity), heq]
  have h' := Nat.cast_lt (α := ℝ) |>.mpr hd
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn.le] at h'
  push_cast at h' ⊢
  field_simp
  linarith

end Row

/-- For each certified row, the probability and cap estimates imply the
advertised partition count. No rounding is left to the caller. -/
theorem table_partition {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ ν : Measure (Directions E)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Set E} {c : ℝ} (r : Row) (hr : r ∈ rows) (hd : Module.finrank ℝ E = r.d)
    (hgood : ∀ K : Set E, IsCompact K → diam K = 1 →
      ∀ e, μ.real {w | badPatch K c r.radiusReal w e} ≤ 1 - r.successReal)
    (hcap : ∀ u : E, ‖u‖ = 1 → r.capReal ≤ ν.real (capPair c r.radiusReal u))
    (hb : IsBounded X) (hpos : 0 < diam X) : StrictPartition X r.pieces := by
  have hv := all_valid r hr
  obtain ⟨_, hr₀, hr₁, _, _, hn, hd', _, hcount⟩ := all_valid r hr
  obtain ⟨h₀, h₁, hδ, hD⟩ := Row.rank_bound (r := r) hr₀ hr₁ hn hd'
  obtain ⟨hp, hp', hc, hB⟩ := Row.trial_bound hv
  have h := borsuk_of_paired_probability hd hv.1 h₀ h₁ hδ hp hp' hc hgood hcap r.trials hb hpos
  rw [← strictMultiCover_one_iff hb, ← coverBelow_diam] at h ⊢
  exact h.pad hpos (by unfold repairCost; omega)

end BorsukParity.TrialData
