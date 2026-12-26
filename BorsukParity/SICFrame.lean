module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! First and second moments of the scores of a regular simplex in the
eight-dimensional space of centered projectors. Removing one vertex
leaves a basis, with dual vectors proportional to differences from the
omitted vertex. -/

open scoped InnerProductSpace
open Finset

namespace BorsukParity.SIC

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {I : Type} [Fintype I]

/-- The real Gram data for nine centered equiangular projectors. -/
structure Frame (s : I → E) : Prop where
  card : Fintype.card I = 9
  dim : Module.finrank ℝ E = 8
  norm : ∀ i, ‖s i‖^2 = 2/3
  gram : ∀ i j, i ≠ j → ⟪s i,s j⟫_ℝ = -1/12

/-- Adding back the trace term recovers the squared overlap. -/
noncomputable def score (s : I → E) (x : E) (i : I) := ⟪s i,x⟫_ℝ + 1/3

namespace Frame

variable {s : I → E}

omit [FiniteDimensional ℝ E] in
private theorem entry [DecidableEq I] (h : Frame s) (i j : I) :
    ⟪s i,s j⟫_ℝ = (if i = j then 3/4 else 0) - 1/12 := by
  by_cases he : i = j
  · subst j
    rw [real_inner_self_eq_norm_sq,h.norm,ite_eq_left rfl]
    norm_num
  rw [h.gram _ _ he,ite_eq_right he]
  norm_num

omit [FiniteDimensional ℝ E] in
theorem center (h : Frame s) : ∑ i, s i = 0 := by
  classical
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  rw [inner_sum]
  simp_rw [h.entry]
  norm_num [Finset.sum_sub_distrib,h.card]

/-- The Gram matrix gives an explicit dual family after omitting one index. -/
theorem span (h : Frame s) : Submodule.span ℝ (Set.range s) = ⊤ := by
  classical
  obtain ⟨o⟩ : Nonempty I := Fintype.card_pos_iff.mp (by rw [h.card]; norm_num)
  let t (i : {i // i ≠ o}) := s i
  have hi : LinearIndependent ℝ t := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha j
    have hdual (i : {i // i ≠ o}) :
        ⟪s j - s o,t i⟫_ℝ = if i = j then 3/4 else 0 := by
      unfold t
      rw [inner_sub_left,h.entry,h.entry,ite_eq_right (Ne.symm i.property)]
      by_cases hij : i = j
      · subst i
        simp
      · rw [ite_eq_right hij,ite_eq_right (fun e => hij (Subtype.ext e.symm))]
        ring
    have he := congrArg (fun z => ⟪s j - s o,z⟫_ℝ) ha
    simp only [inner_sum,real_inner_smul_right,hdual,inner_zero_right,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
    linarith
  have hc : Fintype.card {i // i ≠ o} = Module.finrank ℝ E := by
    rw [h.dim,Fintype.card_subtype_compl (fun i => i = o),Fintype.card_subtype_eq,h.card]
  apply top_unique
  rw [← hi.span_eq_top_of_card_eq_finrank' hc]
  exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨i,rfl⟩)

omit [FiniteDimensional ℝ E] in
private theorem centered_sum (h : Frame s) (x : E) : ∑ i, ⟪s i,x⟫_ℝ = 0 := by
  rw [← sum_inner,h.center,inner_zero_left]

omit [FiniteDimensional ℝ E] in
theorem sum (h : Frame s) (x : E) : ∑ i, score s x i = 3 := by
  simp only [score,Finset.sum_add_distrib,h.centered_sum,Finset.sum_const,Finset.card_univ,h.card]
  norm_num

private theorem centered_pair (h : Frame s) (x y : E) :
    ∑ i, ⟪s i,x⟫_ℝ * ⟪s i,y⟫_ℝ = 3/4*⟪x,y⟫_ℝ := by
  classical
  have hy : y ∈ Submodule.span ℝ (Set.range s) := by rw [h.span]; exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem _ ht =>
    obtain ⟨j,rfl⟩ := ht
    simp only [h.entry,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h.centered_sum,
      mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [real_inner_comm x (s j)]
    ring
  | zero => simp
  | add y z _ _ hy hz =>
    simp only [inner_add_right,mul_add,Finset.sum_add_distrib,hy,hz]
  | smul a y _ hy =>
    simp only [real_inner_smul_right,mul_left_comm _ a,← Finset.mul_sum,hy]

/-- The score pairing is an affine function of the inner product. -/
theorem pair (h : Frame s) (x y : E) :
    ∑ i, score s x i * score s y i = 3/4*⟪x,y⟫_ℝ + 1 := by
  simp only [score,add_mul,mul_add,Finset.sum_add_distrib,h.centered_pair,
    ← Finset.sum_mul,← Finset.mul_sum,h.centered_sum,Finset.sum_const,Finset.card_univ,h.card]
  norm_num

end Frame
end BorsukParity.SIC
