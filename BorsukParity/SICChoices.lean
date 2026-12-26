module

public import BorsukParity.SICDesign
public import BorsukParity.SICExact

@[expose] public section

/-! Assign the labels of the next parallel line to an equality ray.
If that line has no equality ray, all six active labels are available.
The sum on the preferred line is controlled by the sum on the zero line
because the two associated rays are orthogonal. -/

open Metric Set
open scoped InnerProductSpace

namespace BorsukParity.SIC

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {C : Set E} {s : I → E}

/-- Permission to use a label near the equality ray of a given line. -/
def Allowed (C : Set E) (s : I → E) (m : Option (Fin 3)) (k : Fin 3) (i : I) : Prop :=
  ExactZeros C s (line m k) ∧ i ∉ line m k ∧
    (ExactZeros C s (line m (k+1)) → i ∈ line m (k+1))

omit [FiniteDimensional ℝ E] in
theorem Allowed.conflict {m n : Option (Fin 3)} {k l : Fin 3} {i : I}
    (ha : Allowed C s m k i) (hb : Allowed C s n l i)
    (hd : Disjoint (line m k) (line n l)) : False := by
  obtain ⟨rfl,h|h⟩ := parallel _ _ _ _ hd
  · subst l
    exact hb.2.1 (ha.2.2 hb.1)
  subst k
  exact ha.2.1 (hb.2.2 ha.1)

namespace Design

private theorem total (h : Design C s) {y : E} {Z : Finset I}
    (he : ∀ i, score s y i = if i ∈ Z then 0 else 1/2) (x : E) :
    ∑ i ∈ Z, score s x i = 1 - 3/2*⟪x,y⟫_ℝ := by
  have heq : ∑ i, score s x i * score s y i =
      (∑ i, score s x i) / 2 - (∑ i ∈ Z, score s x i) / 2 := by
    have hsum := Finset.sum_add_sum_compl Z (score s x)
    rw [← hsum]
    have hsplit : ∑ i, score s x i * score s y i = ∑ i ∈ Zᶜ, score s x i / 2 := by
      rw [← Finset.sum_add_sum_compl Z]
      have hzero : ∑ i ∈ Z, score s x i * score s y i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [he,ite_eq_left hi,mul_zero]
      rw [hzero,zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [he,ite_eq_right (Finset.mem_compl.mp hi)]
      ring
    rw [hsplit]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    ring
  rw [h.frame.sum,h.frame.pair] at heq
  linarith

private theorem parallel_sum (h : Design C s) {x : E} (hx : x ∈ C)
    {m : Option (Fin 3)} {k : Fin 3}
    (hz : ExactZeros C s (line m k)) (ht : ExactZeros C s (line m (k+1))) :
    3/2 ≤ (∑ i ∈ line m k, score s x i) + ∑ i ∈ line m (k+1), score s x i := by
  obtain ⟨z,hz,ez⟩ := hz
  obtain ⟨t,ht,et⟩ := ht
  have hzt : ⟪z,t⟫_ℝ = -1/3 := by
    have hc : ∑ i ∈ line m (k+1), score s z i = 3/2 := by
      calc
        _ = ∑ _i ∈ line m (k+1), (1/2:ℝ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          exact (ez i).trans (ite_eq_right (fun h =>
            Finset.disjoint_left.mp (next_disjoint m k) h hi))
        _ = _ := by rw [Finset.sum_const,line_card]; norm_num
    rw [h.total et] at hc
    linarith
  have hb := h.lower x hx _ (h.third z hz t ht hzt)
  rw [inner_neg_right,inner_add_right] at hb
  rw [h.total ez,h.total et]
  linarith

private theorem large_score (f : I → ℝ) {A : Finset I} {δ : ℝ} (hd : 0 < δ)
    (hc : A.card = 3 ∨ A.card = 6)
    (hs : (A.card:ℝ)/2 - δ ≤ ∑ i ∈ A, f i) :
    ∃ i ∈ A, 1/2-δ/2 ≤ f i := by
  by_contra! h
  have hh := Finset.sum_le_sum (s := A) (fun i hi => (h i hi).le)
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  rcases hc with h|h <;> rw [h] at hh hs <;> norm_num at hh hs <;> linarith

theorem choose (h : Design C s) {x : E} (hx : x ∈ C) {δ : ℝ} (hd : 0 < δ)
    {m : Option (Fin 3)} {k : Fin 3} (hz : ExactZeros C s (line m k))
    (hs : ∑ i ∈ line m k, score s x i ≤ δ) :
    ∃ i, Allowed C s m k i ∧ 1/2-δ/2 ≤ score s x i := by
  by_cases ht : ExactZeros C s (line m (k+1))
  · have hsum := h.parallel_sum hx hz ht
    obtain ⟨i,hi,he⟩ := large_score (score s x) hd (Or.inl (line_card m (k+1)))
      (by rw [line_card]; push_cast; linarith)
    exact ⟨i,⟨hz,fun h => Finset.disjoint_left.mp (next_disjoint m k) h hi,fun _ => hi⟩,he⟩
  have hc : ((line m k)ᶜ).card = 6 := by
    rw [Finset.card_compl,line_card,h.frame.card]
  have hsum := Finset.sum_add_sum_compl (line m k) (score s x)
  rw [h.frame.sum] at hsum
  obtain ⟨i,hi,he⟩ := large_score (score s x) hd (Or.inr hc)
    (by rw [hc]; push_cast; linarith)
  exact ⟨i,⟨hz,Finset.mem_compl.mp hi,fun e => (ht e).elim⟩,he⟩

end Design
end BorsukParity.SIC
