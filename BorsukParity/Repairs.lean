module

public import BorsukParity.Chords
public import BorsukParity.Selection

@[expose] public section

open Set Metric BorsukFormal

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n B : ℕ}

/-- An oriented unit chord neither of whose endpoints was selected. -/
def Unhit (X : Set E) {n : ℕ} (w : Fin n → E) (x y : E) : Prop :=
  x ∈ X ∧ y ∈ X ∧ dist x y = 1 ∧ ∀ i, x ∉ selected X (w i) ∧ y ∉ selected X (w i)

variable {X : Set E} {w : Fin n → E} {r : ℝ}

private theorem far_chords (hX : IsCompact X) (hd : diam X = 1)
    {x y u v : E} (hxy : x ∈ X ∧ y ∈ X ∧ dist x y = 1) (huv : u ∈ X ∧ v ∈ X ∧ dist u v = 1)
    (hu : 2*r < dist u x) (hv : 2*r < dist v x) :
    2*r < dist (x - y) (u - v) ∧ 2*r < dist (x - y) (v - u) := by
  have bound (a b : E) (ha : a ∈ X) (hb : b ∈ X) (hab : dist a b = 1)
      (hfar : 2*r < dist a x) : 2*r < dist (x - y) (a - b) := by
    have h := (chord_contraction hxy.2.2 hab
      ((dist_le_diam_of_mem hX.isBounded hxy.1 hb).trans_eq hd)
      ((dist_le_diam_of_mem hX.isBounded ha hxy.2.1).trans_eq hd)).1
    rw [dist_comm a x] at hfar
    exact hfar.trans_le ((sq_le_sq₀ dist_nonneg dist_nonneg).mp
      ((le_add_of_nonneg_right (sq_nonneg _)).trans h))
  exact ⟨bound u v huv.1 huv.2.1 huv.2.2 hu,
    bound v u huv.2.1 huv.1 ((dist_comm v u).trans huv.2.2) hv⟩

/-- No separated list of chords in R, allowing either orientation, is
longer than B. -/
def PackingBound (R : E → E → Prop) (r : ℝ) (B : ℕ) : Prop :=
  ∀ (m : ℕ) (x y : Fin m → E), (∀ i, R (x i) (y i)) →
    (∀ i j, i ≠ j → 2*r < dist (x i - y i) (x j - y j) ∧
      2*r < dist (x i - y i) (y j - x j)) → m ≤ B

def UnhitPackingBound (X : Set E) (w : Fin n → E) (r : ℝ) (B : ℕ) : Prop :=
  PackingBound (Unhit X w) r B

/-- A maximal list covers every chord in R even if, after constructing
the list, we choose either one of the two endpoints at each index. -/
theorem repair_family {R : E → E → Prop} (hX : IsCompact X) (hd : diam X = 1)
    (hR : ∀ x y, R x y → x ∈ X ∧ y ∈ X ∧ dist x y = 1)
    (hpack : PackingBound R r B) :
    ∃ m ≤ B, ∃ x y : Fin m → E, (∀ i, R (x i) (y i)) ∧
      ∀ u v, R u v → ∃ i,
        (dist u (x i) ≤ 2*r ∨ dist v (x i) ≤ 2*r) ∧
        (dist u (y i) ≤ 2*r ∨ dist v (y i) ≤ 2*r) := by
  by_contra! hmiss
  have build (m : ℕ) (hm : m ≤ B+1) :
      ∃ x y : Fin m → E, (∀ i, R (x i) (y i)) ∧
        ∀ i j, i ≠ j → 2*r < dist (x i - y i) (x j - y j) ∧
          2*r < dist (x i - y i) (y j - x j) := by
    induction m with
    | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m ih =>
      have hm' := Nat.le_of_succ_le_succ hm
      obtain ⟨x, y, hxy, hsep⟩ := ih (hm'.trans (Nat.le_succ B))
      obtain ⟨u, v, huv, hfar⟩ := hmiss m hm' x y hxy
      have sep (i : Fin m) :
          2*r < dist (x i - y i) (u - v) ∧ 2*r < dist (x i - y i) (v - u) := by
        have h₁ := hR _ _ (hxy i)
        have h₂ := hR _ _ huv
        by_cases hf : dist u (x i) ≤ 2*r ∨ dist v (x i) ≤ 2*r
        · have hfar' := hfar i hf
          have hg : y i ∈ X ∧ x i ∈ X ∧ dist (y i) (x i) = 1 :=
            ⟨h₁.2.1, h₁.1, (dist_comm _ _).trans h₁.2.2⟩
          have h := far_chords hX hd hg h₂ hfar'.1 hfar'.2
          constructor
          · rw [← dist_neg_neg, neg_sub, neg_sub]
            exact h.2
          · rw [← dist_neg_neg, neg_sub, neg_sub]
            exact h.1
        · push Not at hf
          exact far_chords hX hd h₁ h₂ hf.1 hf.2
      refine ⟨Fin.cons u x, Fin.cons v y, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using huv
        | succ i => simpa using hxy i
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact False.elim (hij rfl)
          | succ j =>
            simp only [Fin.cons_zero, Fin.cons_succ]
            constructor
            · rw [dist_comm]
              exact (sep j).1
            · rw [← dist_neg_neg, neg_sub, neg_sub, dist_comm]
              exact (sep j).2
        | succ i =>
          cases j using Fin.cases with
          | zero => simpa using sep i
          | succ j => simpa using hsep i j (fun he => hij (congrArg Fin.succ he))
  obtain ⟨x, y, hxy, hsep⟩ := build (B+1) le_rfl
  exact Nat.not_succ_le_self B (hpack (B+1) x y hxy hsep)

theorem repair_list (hX : IsCompact X) (hd : diam X = 1)
    (hpack : UnhitPackingBound X w r B) :
    ∃ m ≤ B, ∃ x y : Fin m → E, (∀ i, Unhit X w (x i) (y i)) ∧
      ∀ u v, Unhit X w u v → ∃ i,
        (dist u (x i) ≤ 2*r ∨ dist v (x i) ≤ 2*r) ∧
        (dist u (y i) ≤ 2*r ∨ dist v (y i) ≤ 2*r) := by
  exact repair_family hX hd (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) hpack

/-- The unpaired bound always takes the first endpoint of each chord. -/
theorem repair_centers (hX : IsCompact X) (hd : diam X = 1)
    (hpack : UnhitPackingBound X w r B) :
    ∃ c : Fin B → E, ∀ x y, Unhit X w x y →
      ∃ i, dist x (c i) ≤ 2*r ∨ dist y (c i) ≤ 2*r := by
  obtain ⟨m, hm, x, _, _, hc⟩ := repair_list hX hd hpack
  let c : Fin B → E := fun i => if h : i.val < m then x ⟨i.val, h⟩ else 0
  refine ⟨c, fun u v huv => ?_⟩
  obtain ⟨i, hi, _⟩ := hc u v huv
  have he : c (i.castLE hm) = x i := by simp [c, i.isLt]
  exact ⟨i.castLE hm, by rw [he]; exact hi⟩

/-- Deterministic repair using at most one extra piece per
packed chord, followed by one last piece for the uncovered points. -/
theorem partition_of_unhit_packing (hX : IsCompact X) (hd : diam X = 1)
    (hr : 0 < r) (hr' : r < 1/4)
    (hpack : UnhitPackingBound X w r B) :
    StrictPartition X (n+B+1) := by
  obtain ⟨c, hc⟩ := repair_centers hX hd hpack
  let C : Fin B → Set E := fun i => X ∩ closedBall (c i) (2*r)
  have hC (i) : C i ⊆ X ∧ diam (C i) < diam X := by
    refine ⟨inter_subset_left, ?_⟩
    have h : diam (C i) ≤ 2 * (2*r) :=
      diam_le_of_subset_closedBall (by linarith only [hr]) inter_subset_right
    linarith only [h, hd, hr']
  refine partition_of_selection_and_repairs (w := w) hX (hd.symm ▸ zero_lt_one) hC ?_
  intro x hx y hy he
  by_cases h : ∃ i, x ∈ selected X (w i) ∨ y ∈ selected X (w i)
  · exact Or.inl h
  · have unhit : Unhit X w x y :=
      ⟨hx, hy, he.trans hd, fun i =>
        ⟨fun hi => h ⟨i, Or.inl hi⟩, fun hi => h ⟨i, Or.inr hi⟩⟩⟩
    obtain ⟨i, hi⟩ := hc x y unhit
    exact Or.inr ⟨i, hi.imp (fun hxi => ⟨hx, hxi⟩) (fun hyi => ⟨hy, hyi⟩)⟩

end BorsukParity
