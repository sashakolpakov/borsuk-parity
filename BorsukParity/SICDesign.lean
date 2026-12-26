module

public import BorsukParity.SICLines
public import BorsukParity.SICFrame
public import BorsukParity.Multiplicity

@[expose] public section

/-! Nine labels for the full complex projector set. Near the threshold
one half, four common high scores already rule out a diameter pair.
It follows that any conflict involves disjoint lines of the affine plane. -/

open Metric Set
open scoped InnerProductSpace

namespace BorsukParity.SIC

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {C : Set E} {s : I → E}

structure Design (C : Set E) (s : I → E) : Prop where
  frame : Frame s
  compact : IsCompact C
  diam : Metric.diam C ^ 2 = 2
  norm : ∀ x ∈ C, ‖x‖^2 = 2/3
  references : ∀ i, s i ∈ C
  lower : ∀ x ∈ C, ∀ y ∈ C, -1/3 ≤ ⟪x,y⟫_ℝ
  third : ∀ x ∈ C, ∀ y ∈ C, ⟪x,y⟫_ℝ = -1/3 → -(x+y) ∈ C
  lines : ∀ x ∈ C, ∀ Z : Finset I, Z.card = 3 →
    (∀ i ∈ Z, score s x i = 0) → ∃ m k, Z = line m k

namespace Design

omit [FiniteDimensional ℝ E] in
theorem nonneg (h : Design C s) {x : E} (hx : x ∈ C) (i : I) : 0 ≤ score s x i := by
  unfold score
  linarith [h.lower _ (h.references i) _ hx]

theorem squares (h : Design C s) {x : E} (hx : x ∈ C) : ∑ i, score s x i ^ 2 = 3/2 := by
  simp_rw [sq]
  rw [h.frame.pair,real_inner_self_eq_norm_sq,h.norm x hx]
  norm_num

omit [FiniteDimensional ℝ E] in
theorem bessel (h : Design C s) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hd : ⟪x,y⟫_ℝ = -1/3) (i : I) : score s x i + score s y i ≤ 1 := by
  have he := h.nonneg (h.third x hx y hy hd) i
  simp only [score,inner_neg_right,inner_add_right] at he ⊢
  linarith

private theorem complement_card : ∀ m k n l,
    ¬Disjoint (line m k) (line n l) → 4 ≤ ((line m k ∪ line n l)ᶜ).card := by
  decide +kernel

theorem disjoint (h : Design C s) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hd : ⟪x,y⟫_ℝ = -1/3) {m n : Option (Fin 3)} {k l : Fin 3}
    (hZ : ∀ i ∉ line m k, 49/100 ≤ score s x i)
    (hT : ∀ i ∉ line n l, 49/100 ≤ score s y i) :
    Disjoint (line m k) (line n l) := by
  by_contra hne
  let A := (line m k ∪ line n l)ᶜ
  have ha : (4:ℝ) ≤ A.card := by exact_mod_cast complement_card m k n l hne
  have hb : ∑ _i ∈ A, ((49/100:ℝ)*(49/100)) ≤ ∑ i, score s x i * score s y i := by
    refine le_trans (b := ∑ i ∈ A, score s x i * score s y i) ?_ ?_
    · refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_compl.mp hi
      exact mul_le_mul (hZ i (fun h => hi' (Finset.mem_union_left _ h)))
        (hT i (fun h => hi' (Finset.mem_union_right _ h))) (by norm_num) (h.nonneg hx i)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun i _ _ => mul_nonneg (h.nonneg hx i) (h.nonneg hy i))
  rw [Finset.sum_const,nsmul_eq_mul,h.frame.pair,hd] at hb
  linarith

end Design
end BorsukParity.SIC
