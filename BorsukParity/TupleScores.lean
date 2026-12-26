module

public import BorsukParity.ThinCover
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

namespace BorsukParity

variable {s n k q : ℕ}

/-- At most s−1 labels strictly exceed the lowest winning score. -/
private theorem winning_threshold (v : Fin n → ℝ) (hs : 1 ≤ s) (hsn : s ≤ n) :
    ∃ t : ℝ, (∀ i, scoreWins s v i → t ≤ v i) ∧
      Fintype.card {i // t < v i} < s := by
  classical
  obtain ⟨e, he⟩ := scoreWins_cover v hs hsn
  let : Nonempty {i // scoreWins s v i} := ⟨⟨e ⟨0, hs⟩, he _⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_min (fun k : {k // scoreWins s v k} => v k)
  refine ⟨v i, fun j hj => hi ⟨j, hj⟩, ?_⟩
  by_contra! h
  obtain ⟨b, hb⟩ := labels_of_card h
  obtain ⟨j, hj⟩ := i.property b
  exact (hb j).not_ge hj

/-- Count distinct labels across a tuple. Strict winners cost k(s−1);
it suffices to bound the union of the tie sets by q+k. A label that
ties at several neighbors is counted only once. -/
theorem free_tuple_labels (v : Fin k → Fin n → ℝ) (hs : 1 ≤ s)
    (hn : (k+1)*s + q ≤ n)
    (htie : ∀ (e : Fin (q+k+1) ↪ Fin n) (σ : Fin (q+k+1) → Fin k) (t : Fin k → ℝ),
      ¬ ∀ i, v (σ i) (e i) = t (σ i)) :
    ∃ e : Fin s ↪ Fin n, ∀ j i, ¬ scoreWins s (v i) (e j) := by
  classical
  rw [Nat.add_mul, one_mul] at hn
  choose t ht hlt using fun i => winning_threshold (v i) hs (by omega)
  let B := fun j => ∃ i, t i < v i j
  let L := fun j => ∃ i, v i j = t i
  have hB : Fintype.card {j // B j} ≤ k*(s-1) := by
    let f : {j // B j} → Σ i, {j // t i < v i j} :=
      fun j => ⟨j.property.choose, j.val, j.property.choose_spec⟩
    have hf : Function.Injective f := by
      intro a b hab
      exact Subtype.ext (congrArg (fun p : Σ i, {j // t i < v i j} => p.2.val) hab)
    apply (Fintype.card_le_of_injective f hf).trans
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _i : Fin k, (s-1) := Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (hlt i)
      _ = k*(s-1) := by simp
  have hL : Fintype.card {j // L j} < q+k+1 := by
    by_contra! h
    obtain ⟨e, he⟩ := labels_of_card h
    exact htie e (fun j => (he j).choose) t fun j => (he j).choose_spec
  let P := fun j => ∃ i, scoreWins s (v i) j
  have hw : P ≤ fun j => B j ∨ L j := by
    rintro j ⟨i, hi⟩
    rcases (ht i j hi).lt_or_eq with h | h
    · exact Or.inl ⟨i, h⟩
    · exact Or.inr ⟨i, h.symm⟩
  have hu := (Fintype.card_subtype_mono _ _ hw).trans (Fintype.card_subtype_or B L)
  have hid : k*(s-1) + k = k*s := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hs]
  have hfree : s ≤ Fintype.card {j // ¬ P j} := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    omega
  obtain ⟨e, he⟩ := labels_of_card hfree
  exact ⟨e, fun j i hi => he j ⟨i, hi⟩⟩

end BorsukParity
