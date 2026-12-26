module

public import BorsukParity.LatitudeSpectrum

@[expose] public section

/-! Sum the degree estimates for a support field. Degree k of the
support function feeds degrees k−1 and k+1 of the field. The only
unpaired term is the constant component, which feeds degree one. -/

namespace BorsukParity

theorem support_series {m t : ℝ} (hm : 13 ≤ m) {a b : ℕ → ℝ} {A B : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hs : HasSum a A)
    (hr : HasSum (fun j => latitudeEigen m t j * b j) B)
    (he : ∀ j, b j = ((m+j:ℝ)^2*((j:ℝ)+1)/(2*j+m:ℝ))*a (j+1) +
      if j = 0 then 0 else ((2-(j:ℝ))^2*(j+m-3:ℝ)/(2*j+m-4:ℝ))*a (j-1))
    (h1 : latitudeEigen m t 1 = -t)
    (hc : ∀ k : ℕ, 1 ≤ k →
      (k:ℝ)*(k+m-1:ℝ)^2*latitudeEigen m t (k-1) +
        ((k:ℝ)-1)^2*(k+m-2:ℝ)*latitudeEigen m t (k+1) ≤ m*(2*k+m-2:ℝ)) :
    B ≤ -t * a 0 + m*(A - a 0) := by
  let p (j : ℕ) := ((m+j:ℝ)^2*((j:ℝ)+1)/(2*j+m:ℝ))*a (j+1)
  let L (j : ℕ) := latitudeEigen m t j * p j
  let R (j : ℕ) := latitudeEigen m t j * b j - L j
  have hm' : 0 < m := by linarith
  -- Absolute summability of the weighted series suffices for the split.
  have hL : Summable L := by
    refine hr.summable.norm.of_norm_bounded fun j => ?_
    have hp : 0 ≤ p j := mul_nonneg (by positivity) (ha _)
    have hpb : p j ≤ b j := by
      rw [he j]
      refine le_add_of_nonneg_right ?_
      split
      · exact le_rfl
      · have hnum : 0 ≤ (j:ℝ) + m - 3 := by linarith
        have hden : 0 ≤ 2*(j:ℝ) + m - 4 := by linarith
        exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hnum) hden) (ha _)
    unfold L
    rw [norm_mul _ (p j),norm_mul _ (b j),Real.norm_of_nonneg hp,Real.norm_of_nonneg (hb j)]
    exact mul_le_mul_of_nonneg_left hpb (norm_nonneg _)
  have hR : HasSum R (B - ∑' j, L j) := hr.sub hL.hasSum
  have hR' := (hasSum_nat_add_iff' 2).mpr hR
  have hzero : R 0 = 0 := by simp [R,L,p,he 0]
  have hone : R 1 = -t * a 0 := by
    have hden : m - 2 ≠ 0 := by linarith
    have hu : 2*(1:ℝ)+m-4 = m-2 := by ring
    have hv : (1:ℝ)+m-3 = m-2 := by ring
    unfold R L p
    rw [he 1,h1,mul_add,add_sub_cancel_left,ite_eq_right (by decide),Nat.cast_one,
      hu,hv,show (2-(1:ℝ))^2=1 by norm_num,one_mul,div_self hden,one_mul]
  rw [Finset.sum_range_succ,Finset.sum_range_one,hzero,zero_add,hone] at hR'
  have hs' := (hasSum_nat_add_iff' 1).mpr hs
  rw [Finset.sum_range_one] at hs'
  have step (i : ℕ) : L i + R (i+2) ≤ m * a (i+1) := by
    have hk := hc (i+1) (by omega)
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hk
    have hd : 0 < 2*(i:ℝ)+m := by positivity
    have hw := mul_le_mul_of_nonneg_right hk (ha (i+1))
    have hR2 : R (i+2) = latitudeEigen m t (i+2) *
        (((2-((i:ℝ)+2))^2*((i:ℝ)+2+m-3)/(2*((i:ℝ)+2)+m-4))*a (i+1)) := by
      unfold R L p
      rw [he (i+2),ite_eq_right (by omega),mul_add,add_sub_cancel_left]
      rw [Nat.cast_add,Nat.cast_ofNat,show i+2-1 = i+1 by omega]
    unfold L p
    rw [hR2,show 2*((i:ℝ)+2)+m-4 = 2*i+m by ring]
    field_simp
    convert hw using 1 <;> ring
  have h := hasSum_le step (hL.hasSum.add hR') (hs'.mul_left m)
  linarith

end BorsukParity
