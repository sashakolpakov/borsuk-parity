module

public import BorsukFormal.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Paired repairs in §8. Each listed chord offers a choice of two
endpoint balls. When two centers are close, one piece can contain both
chosen balls intersected with X. -/

open Set Metric BorsukFormal

namespace BorsukParity

variable {E : Type*} [MetricSpace E] {X : Set E} {r : ℝ} {m D : ℕ}

private theorem patch_union_diam (hX : IsCompact X) (hr : 0 < r) (hr' : r < 1/4)
    {u v : E} (hu : u ∈ X) (h : dist u v < 1-4*r) :
    diam ((X ∩ closedBall u (2*r)) ∪ (X ∩ closedBall v (2*r))) < 1 := by
  have hc := (hX.inter_right (isClosed_closedBall (x := u) (ε := 2*r))).union
    (hX.inter_right (isClosed_closedBall (x := v) (ε := 2*r)))
  obtain ⟨x, hx, y, hy, he⟩ := exists_dist_eq_diam_of_isCompact hc
    ⟨u, Or.inl ⟨hu, mem_closedBall_self (by linarith)⟩⟩
  rw [← he]
  have near {a b p q : E} (ha : a ∈ closedBall p (2*r)) (hb : b ∈ closedBall q (2*r))
      (hpq : dist p q < 1-4*r) : dist a b < 1 := by
    have hb' := mem_closedBall.mp hb
    rw [dist_comm] at hb'
    linarith only [dist_triangle4 a p q b, mem_closedBall.mp ha, hb', hpq]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact near hx.2 hy.2 (by rw [dist_self]; linarith)
  · exact near hx.2 hy.2 h
  · exact near hx.2 hy.2 (by rw [dist_comm]; exact h)
  · exact near hx.2 hy.2 (by rw [dist_self]; linarith)

/-- Work on the remaining indices, removing two each time we combine
their endpoint patches. A separated remainder costs one piece per index. -/
private theorem paired_subset (hX : IsCompact X) (hr : 0 < r) (hr' : r < 1/4)
    (p : Fin m → Bool → E) (hp : ∀ i b, p i b ∈ X)
    (hbound : ∀ S : Finset (Fin m), (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ a b, 1-4*r ≤ dist (p i a) (p j b)) → S.card ≤ D) (S : Finset (Fin m)) :
    ∃ C : Fin (min S.card ((S.card+D)/2)) → Set E, (∀ j, C j ⊆ X ∧ diam (C j) < 1) ∧
      ∀ i ∈ S, ∃ (b : Bool) (j : Fin (min S.card ((S.card+D)/2))),
        X ∩ closedBall (p i b) (2*r) ⊆ C j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.card ≤ D
    · rw [show min S.card ((S.card+D)/2) = S.card by omega]
      let C (j : Fin S.card) := X ∩ closedBall (p (S.equivFin.symm j) false) (2*r)
      refine ⟨C, fun j => ⟨inter_subset_left, ?_⟩, ?_⟩
      · have h : diam (C j) ≤ 2*(2*r) :=
          diam_le_of_subset_closedBall (by linarith) inter_subset_right
        linarith
      · intro i hi
        refine ⟨false, S.equivFin ⟨i, hi⟩, ?_⟩
        simp [C]
    · have hclose := mt (hbound S) hs
      push Not at hclose
      obtain ⟨i, hi, j, hj, hne, a, b, hab⟩ := hclose
      let T := (S.erase i).erase j
      have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hne.symm, hj⟩
      have ht : T ⊂ S :=
        Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset hi)
      obtain ⟨C, hC, hc⟩ := ih T ht
      have hcard : T.card + 2 = S.card := by
        rw [← Finset.card_erase_add_one hi, ← Finset.card_erase_add_one hj']
      rw [show min S.card ((S.card+D)/2) = min T.card ((T.card+D)/2) + 1 by omega]
      let U := (X ∩ closedBall (p i a) (2*r)) ∪ (X ∩ closedBall (p j b) (2*r))
      refine ⟨Fin.cons U C, ?_, ?_⟩
      · intro k
        cases k using Fin.cases with
        | zero =>
          rw [Fin.cons_zero]
          exact ⟨union_subset inter_subset_left inter_subset_left,
            patch_union_diam hX hr hr' (hp i a) hab⟩
        | succ k => simpa only [Fin.cons_succ] using hC k
      · intro k hk
        by_cases hki : k = i
        · subst k
          exact ⟨a, 0, by rw [Fin.cons_zero]; exact subset_union_left⟩
        by_cases hkj : k = j
        · subst k
          exact ⟨b, 0, by rw [Fin.cons_zero]; exact subset_union_right⟩
        obtain ⟨c, l, hl⟩ := hc k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, hk⟩⟩)
        exact ⟨c, l.succ, by rw [Fin.cons_succ]; exact hl⟩

/-- If at most D chords can have all their endpoints mutually separated
across distinct chords, at most ⌊(m+D)/2⌋ pieces suffice, and never more
than m. Each listed chord contributes one whole endpoint patch. -/
theorem paired_patches (hX : IsCompact X) (hr : 0 < r) (hr' : r < 1/4)
    (p : Fin m → Bool → E) (hp : ∀ i b, p i b ∈ X)
    (hbound : ∀ S : Finset (Fin m), (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ a b, 1-4*r ≤ dist (p i a) (p j b)) → S.card ≤ D) :
    ∃ C : Fin (min m ((m+D)/2)) → Set E, (∀ j, C j ⊆ X ∧ diam (C j) < 1) ∧
      ∀ i, ∃ (b : Bool) (j : Fin (min m ((m+D)/2))), X ∩ closedBall (p i b) (2*r) ⊆ C j := by
  have h := paired_subset hX hr hr' p hp hbound Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h
  obtain ⟨C, hC, hc⟩ := h
  exact ⟨C, hC, fun i => hc i (Finset.mem_univ i)⟩

end BorsukParity
