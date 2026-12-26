module

public import BorsukParity.SICLines
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Stability of the nine overlaps. Their first two moments force every
overlap to be close to zero or one half. After counting three small entries,
the sum of their values is exactly the squared error of that rounding. -/

namespace BorsukParity.SIC

noncomputable def low (f : I → ℝ) := Finset.univ.filter fun i => f i ≤ 1/4

private theorem sum_low (f g : I → ℝ) :
    (∑ i, if i ∈ low f then g i else 0) = ∑ i ∈ low f, g i := by
  rw [← Finset.sum_filter]
  simp

private theorem nine (x : ℝ) : (∑ _i : I, x) = 9*x := by
  simp [I]

theorem stability {f : I → ℝ} {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/1000000)
    (hn : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 3) (hsq : ∑ i, f i ^ 2 = 3/2)
    (hu : ∀ i, f i ≤ 1/2+δ) :
    (low f).card = 3 ∧ (∀ i ∈ low f, f i ≤ 12*δ) ∧
      (∀ i ∉ low f, 1/2-12*δ ≤ f i) ∧ ∑ i ∈ low f, f i ≤ δ := by
  have htotal : ∑ i, f i*(1/2+δ-f i) = 3*δ := by
    simp_rw [mul_sub,← sq]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hs,hsq]
    ring
  have hsmall (i : I) : f i*(1/2+δ-f i) ≤ 3*δ := by
    rw [← htotal]
    exact Finset.single_le_sum (f := fun j => f j*(1/2+δ-f j))
      (fun j _ => mul_nonneg (hn j) (sub_nonneg.mpr (hu j))) (Finset.mem_univ i)
  have hlow (i) (hi : i ∈ low f) : f i ≤ 12*δ := by
    have h : 1/4 ≤ 1/2+δ-f i := by linarith [(Finset.mem_filter.mp hi).2]
    linarith only [hsmall i,mul_le_mul_of_nonneg_left h (hn i)]
  have hhigh (i) (hi : i ∉ low f) : 1/2-12*δ ≤ f i := by
    have h : 1/4 ≤ f i := le_of_not_ge fun h =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
    linarith only [hsmall i,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (hu i)),hd]
  let g (i : I) : ℝ := if i ∈ low f then 0 else 1/2
  have herr (i) : |f i-g i| ≤ 12*δ := by
    unfold g
    split
    · rename_i hi
      rw [sub_zero,abs_of_nonneg (hn i)]
      exact hlow i hi
    · rename_i hi
      rw [abs_le]
      constructor <;> linarith only [hd,hhigh i hi,hu i]
  have hg : ∑ i, g i = 9/2-((low f).card:ℝ)/2 := by
    have he (i) : g i = 1/2 - if i ∈ low f then 1/2 else 0 := by
      unfold g
      split <;> ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib,nine,sum_low f (fun _ => 1/2),
      Finset.sum_const,nsmul_eq_mul]
    ring
  have hcount : (low f).card = 3 := by
    have h : |∑ i, (f i-g i)| ≤ 9*(12*δ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ => herr i).trans_eq (nine _))
    rw [Finset.sum_sub_distrib,hs,hg,abs_le] at h
    have hl : (2:ℝ) < (low f).card := by linarith
    have hu' : ((low f).card:ℝ) < 4 := by linarith
    have h₁ : 2 < (low f).card := by exact_mod_cast hl
    have h₂ : (low f).card < 4 := by exact_mod_cast hu'
    omega
  refine ⟨hcount,hlow,hhigh,?_⟩
  have he (i) : (f i-g i)^2 = f i^2-f i + g i*(1/2) +
      if i ∈ low f then f i else 0 := by
    unfold g
    split <;> ring
  have hsum : (∑ i, (f i-g i)^2) = ∑ i ∈ low f, f i := by
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul,hsq,hs,hg,hcount,sum_low]
    push_cast
    ring
  rw [← hsum]
  calc
    _ ≤ ∑ _i : I, (12*δ)^2 := Finset.sum_le_sum fun i _ =>
      (sq_abs (f i-g i)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (herr i) 2)
    _ = 9*(12*δ)^2 := nine _
    _ ≤ δ := by linarith only [hd,mul_le_mul_of_nonneg_right hd' hd.le]

end BorsukParity.SIC
