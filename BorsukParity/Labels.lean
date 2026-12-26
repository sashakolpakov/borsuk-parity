module

public import BorsukParity.Signs

@[expose] public section

namespace BorsukParity

/-- The sign product, encoding the positive sign by true. -/
def parity : {k : ℕ} → (Fin k → Bool) → Bool
  | 0, _ => true
  | _+1, s => s 0 == parity (fun i => s i.succ)

private def flipAt {k : ℕ} (s : Fin k → Bool) (i : Fin k) : Fin k → Bool :=
  fun j => if j = i then !(s j) else s j

private theorem parity_flip {k : ℕ} (s : Fin k → Bool) (i : Fin k) :
    parity (flipAt s i) = !(parity s) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      have tail : (fun j : Fin k => flipAt s 0 j.succ) = (fun j => s j.succ) := by
        funext j
        exact ite_eq_right (Fin.succ_ne_zero j)
      rw [parity, parity, tail]
      have head : flipAt s 0 0 = !(s 0) := ite_eq_left rfl
      rw [head]
      cases s 0 <;> cases parity (fun j : Fin k => s j.succ) <;> rfl
    | succ i =>
      have tail : (fun j : Fin k => flipAt s i.succ j.succ) =
          flipAt (fun j => s j.succ) i := by
        funext j
        simp [flipAt]
      rw [parity, parity, tail, ih]
      have head : flipAt s i.succ 0 = s 0 := ite_eq_right (Ne.symm (Fin.succ_ne_zero i))
      rw [head]
      cases s 0 <;> cases parity (fun j : Fin k => s j.succ) <;> rfl

/-- The leading sign makes the product of all signs positive. -/
def label {k : ℕ} (t : Fin k → Bool) : Fin (k+1) → Bool :=
  Fin.cases (parity t) t

/-- Prescribing the signs off one coordinate always permits a parity extension. -/
private theorem label_except {k : ℕ} (s : Fin (k+1) → Bool) (i : Fin (k+1)) :
    ∃ t : Fin k → Bool, ∀ j, j ≠ i → label t j = s j := by
  let t : Fin k → Bool := fun j => s j.succ
  cases i using Fin.cases with
  | zero =>
    refine ⟨t, ?_⟩
    intro j hj
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j => rfl
  | succ i =>
    by_cases h : parity t = s 0
    · refine ⟨t, ?_⟩
      intro j _
      cases j using Fin.cases with
      | zero => exact h
      | succ j => rfl
    · refine ⟨flipAt t i, ?_⟩
      intro j hj
      cases j using Fin.cases with
      | zero =>
        change parity (flipAt t i) = s 0
        rw [parity_flip]
        exact (Bool.eq_not_of_ne (Ne.symm h)).symm
      | succ j =>
        have hji : j ≠ i := fun hji => hj (congrArg Fin.succ hji)
        change flipAt t i j = t j
        simp [flipAt, hji]

/-- Reverse at most one sign, choosing a coordinate of minimum magnitude. -/
theorem label_cover {k : ℕ} (x : Fin (k+1) → ℝ) :
    ∃ t : Fin k → Bool, Fits (label t) x := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin (k+1) => |x j|) Finset.univ_nonempty
  let s : Fin (k+1) → Bool := fun j => decide (0 ≤ x j)
  obtain ⟨t, ht⟩ := label_except s i
  refine ⟨t, Or.inr ⟨i, fun j => hi j (Finset.mem_univ j), ?_⟩⟩
  intro j hj
  rw [ht j hj]
  simp only [s, decide_eq_true_eq]
  split
  · assumption
  · exact le_of_not_ge ‹¬ 0 ≤ x j›

end BorsukParity
