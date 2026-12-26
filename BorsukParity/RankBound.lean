module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped InnerProductSpace
open Finset

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d l : ℕ}

private theorem square_sum_bound (u : Fin l → ℝ) :
    (∑ i, u i)^2 ≤ (l : ℝ) * ∑ i, (u i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) u

/-- The trace inequality for the Gram matrix, obtained by summing over
an orthonormal basis of the ambient space. -/
theorem gram_square_bound (hd : Module.finrank ℝ E = d) (y : Fin l → E) :
    (∑ i, ‖y i‖^2)^2 ≤ (d : ℝ) * ∑ i, ∑ j, ⟪y i, y j⟫_ℝ^2 := by
  let b : OrthonormalBasis (Fin d) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
  let v (k : Fin d) := ∑ i, ⟪y i, b k⟫_ℝ • y i
  have trace : ∑ k, ⟪b k, v k⟫_ℝ = ∑ i, ‖y i‖^2 := by
    simp only [v, inner_sum, real_inner_smul_right]
    rw [sum_comm]
    simp_rw [b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]
  have energy : ∑ k, ‖v k‖^2 = ∑ i, ∑ j, ⟪y i, y j⟫_ℝ^2 := by
    calc
      _ = ∑ k, ∑ i, ∑ j, (⟪y i, b k⟫_ℝ * ⟪b k, y j⟫_ℝ) * ⟪y i, y j⟫_ℝ := by
        refine sum_congr rfl fun k _ => ?_
        rw [← real_inner_self_eq_norm_sq]
        simp only [v, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [real_inner_comm (b k) (y j), real_inner_comm (y i) (y j)]
        ring
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [← sum_mul, b.sum_inner_mul_inner, pow_two]
  rw [← trace, ← energy]
  refine (square_sum_bound _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine sum_le_sum fun k _ => ?_
  have ha := abs_real_inner_le_norm (b k) (v k)
  rw [b.orthonormal.norm_eq_one k, one_mul] at ha
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2

omit [FiniteDimensional ℝ E] in
/-- Sum the polynomial (t-a)(t-1) on squared distances. The diagonal
contributes l*a, and centering kills all linear inner product terms. -/
private theorem centered_distance_bound {a : ℝ} (y : Fin l → E) (hy : ∑ i, y i = 0)
    (hx : ∀ i j, i ≠ j → a ≤ dist (y i) (y j)^2 ∧ dist (y i) (y j)^2 ≤ 1) :
    4 * (∑ i, ‖y i‖^2)^2 + 4 * (∑ i, ∑ j, ⟪y i, y j⟫_ℝ^2) ≤
      2 * (l : ℝ) * (1+a) * (∑ i, ‖y i‖^2) - a*l*(l-1 : ℝ) := by
  let u (i : Fin l) := ‖y i‖^2
  let F (i j : Fin l) := u i ^ 2 - (1+a)*u i + (1+a-4*u i)*⟪y i, y j⟫_ℝ
  have hrow (i : Fin l) : ∑ j, F i j = (l : ℝ) * (u i ^ 2 - (1+a)*u i) := by
    simp only [F, sum_add_distrib, ← Finset.mul_sum, ← inner_sum, hy, inner_zero_right,
      mul_zero, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hF : ∑ i, ∑ j, F i j = (l : ℝ) * ((∑ i, u i ^ 2) - (1+a) * (∑ i, u i)) := by
    simp_rw [hrow]
    rw [← Finset.mul_sum, sum_sub_distrib, ← Finset.mul_sum]
  have hpair (i j : Fin l) :
      F i j + F j i + 2 * u i * u j + 4 * ⟪y i, y j⟫_ℝ^2 + a ≤
        if i = j then a else 0 := by
    have ht : (dist (y i) (y j)^2 - a) * (dist (y i) (y j)^2 - 1) ≤
        if i = j then a else 0 := by
      split
      · rename_i h
        simp [h]
      · rename_i h
        exact mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hx i j h).1) (sub_nonpos.mpr (hx i j h).2)
    refine le_trans (le_of_eq ?_) ht
    simp only [F, u, dist_eq_norm, norm_sub_sq_real]
    rw [real_inner_comm (y i) (y j)]
    ring
  have hsum := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => hpair i j
  have hF' : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := sum_comm
  simp only [sum_add_distrib, hF', hF, ← Finset.mul_sum, ← Finset.sum_mul, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true] at hsum
  change 4 * (∑ i, u i)^2 + _ ≤ 2 * (l : ℝ) * (1+a) * (∑ i, u i) - _
  linarith only [hsum, square_sum_bound u]

private theorem count_of_moments {d l a S G : ℝ} (hd : 0 < d) (hl : 0 < l)
    (ha : 0 < a) (hδ : d * ((1-a)^2/(4*a)) < 1)
    (hG : S^2 ≤ d*G)
    (hm : 4*S^2 + 4*G ≤ 2*l*(1+a)*S - a*l*(l-1)) :
    l ≤ (d+1)/(1-d*((1-a)^2/(4*a))) := by
  have hq : 4*(d+1)*S^2 - 2*d*l*(1+a)*S + d*a*l*(l-1) ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_left hm hd.le, hG]
  have hfinal : 4*a*l - d*l*(1-a)^2 ≤ 4*a*(d+1) := by
    apply le_of_mul_le_mul_left _ (mul_pos hd hl)
    linarith only [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*(d+1)) hq,
      sq_nonneg (4*(d+1)*S - d*l*(1+a))]
  rw [le_div_iff₀ (sub_pos.mpr hδ)]
  field_simp
  linarith only [hfinal]

/-- The near-equidistant rank estimate in the repair argument of §8.
The interval [a,1] controls squared pairwise distances off the diagonal. -/
theorem near_equidistant_bound (hd : Module.finrank ℝ E = d) (hd' : 0 < d) {a : ℝ}
    (ha : 0 < a) (hδ : (d : ℝ) * ((1-a)^2/(4*a)) < 1)
    (x : Fin l → E)
    (hx : ∀ i j, i ≠ j → a ≤ dist (x i) (x j)^2 ∧ dist (x i) (x j)^2 ≤ 1) :
    (l : ℝ) ≤ (d+1:ℝ)/(1-(d:ℝ)*((1-a)^2/(4*a))) := by
  rcases Nat.eq_zero_or_pos l with h | h
  · rw [h, Nat.cast_zero]
    exact div_nonneg (by positivity) (sub_pos.mpr hδ).le
  have hl : 0 < (l : ℝ) := by exact_mod_cast h
  let z := (l : ℝ)⁻¹ • (∑ i, x i)
  let y (i : Fin l) := x i - z
  have hy : ∑ i, y i = 0 := by
    simp only [y, z, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hl.ne', one_smul, sub_self]
  have hx' : ∀ i j, i ≠ j → a ≤ dist (y i) (y j)^2 ∧ dist (y i) (y j)^2 ≤ 1 := by
    simpa only [y, dist_sub_right] using hx
  exact count_of_moments (by exact_mod_cast hd') hl ha hδ (gram_square_bound hd y)
    (centered_distance_bound y hy hx')

end BorsukParity
