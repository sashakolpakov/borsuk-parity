module

public import BorsukParity.PhaseFits
public import BorsukParity.PhaseSum

@[expose] public section

/-! Orient the central phase cell to exclude one real equation on the
first and last coordinates. The sign of the constant term determines
which of the two opposite orientations to use. -/

open scoped ComplexConjugate

namespace BorsukParity.Phase

noncomputable def shift (a : ℂ) (z : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  if i = 0 then a*z 0 else z i

@[fun_prop] theorem continuous_shift (a : ℂ) : Continuous (shift a) := by
  apply continuous_pi
  intro i
  by_cases hi : i = 0
  · simp only [shift,ite_eq_left hi]
    fun_prop
  · simp only [shift,ite_eq_right hi]
    fun_prop

theorem shift_norm {a : ℂ} (ha : ‖a‖ = 1) (z : Fin 3 → ℂ) (i : Fin 3) :
    ‖shift a z i‖ = ‖z i‖ := by
  by_cases hi : i = 0 <;> simp [shift,hi,ha]

theorem shift_zero_iff {a : ℂ} (ha : ‖a‖ = 1) {z : Fin 3 → ℂ} {i : Fin 3} :
    shift a z i = 0 ↔ z i = 0 := by
  rw [← norm_eq_zero,shift_norm ha,norm_eq_zero]

theorem closed_shift (j : Fin 7) (a : ℂ) :
    IsClosed {z : Fin 3 → ℂ | Fits j (shift a z)} :=
  (closed_fits j).preimage (continuous_shift a)

theorem shifted_disjoint {j : Fin 7} {a : ℂ} (ha : ‖a‖ = 1) {z w : Fin 3 → ℂ}
    (hz : Fits j (shift a z)) (hw : Fits j (shift a w))
    (he : ∑ i, conj (z i)*w i = 0) : ∀ i, z i = 0 ∨ w i = 0 := by
  have hi : ∑ i, conj (shift a z i)*shift a w i = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro i _
    by_cases h : i = 0
    · subst i
      simp only [shift,ite_true,map_mul]
      rw [show conj a * conj (z 0) * (a*w 0) = (a*conj a) * (conj (z 0)*w 0) by ring,
        Complex.mul_conj,Complex.normSq_eq_norm_sq,ha,one_pow,Complex.ofReal_one,one_mul]
    · simp [shift,h]
  simpa only [shift_zero_iff ha] using fits_disjoint hz hw hi

private theorem central_positive {z : Fin 3 → ℂ} (hz : Fits 0 z) (h₀ : z 0 ≠ 0)
    (h₂ : z 2 ≠ 0) : 0 < (z 0 * conj (z 2)).re := by
  obtain ⟨x,y,h,u,hu,hx,_,hy⟩ := hz
  norm_num at hx
  have he : z 0 * conj (z 2) = ((‖z 0‖*‖z 2‖ : ℝ):ℂ)*phase x := by
    calc
      _ = (‖z 0‖:ℂ)*u*phase x * conj ((‖z 2‖:ℂ)*u) :=
        congrArg₂ (· * ·) hx (congrArg _ hy)
      _ = ((‖z 0‖*‖z 2‖ : ℝ):ℂ)*phase x*(u*conj u) := by
        rw [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
        ring
      _ = _ := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,one_pow,
        Complex.ofReal_one,mul_one]
  rw [he,Complex.re_ofReal_mul]
  exact mul_pos (mul_pos (norm_pos_iff.mpr h₀) (norm_pos_iff.mpr h₂)) (positive_real h.1)

private theorem align (L : ℂ) (hL : L ≠ 0) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ z : Fin 3 → ℂ, Fits 0 (shift a z) →
      z 0 ≠ 0 → z 2 ≠ 0 → 0 < (z 0 * conj (z 2) * L).re := by
  let a := Complex.exp ((L.arg:ℂ)*Complex.I)
  have ha : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨a,ha,?_⟩
  intro z hz h₀ h₂
  have h := central_positive hz ((shift_zero_iff ha).not.mpr h₀) ((shift_zero_iff ha).not.mpr h₂)
  have he : z 0 * conj (z 2) * L = (‖L‖:ℂ) * (shift a z 0 * conj (shift a z 2)) := by
    calc
      _ = z 0 * conj (z 2) * ((‖L‖:ℂ)*a) :=
        congrArg (z 0 * conj (z 2) * ·) (Complex.norm_mul_exp_arg_mul_I L).symm
      _ = _ := by simp only [shift,ite_true,ite_eq_right (by decide : (2:Fin 3) ≠ 0)]; ring
  rw [he,Complex.re_ofReal_mul]
  exact mul_pos (norm_pos_iff.mpr hL) h

theorem shift_exists (b : ℝ) (L : ℂ) (hne : b ≠ 0 ∨ L ≠ 0) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ z : Fin 3 → ℂ, Fits 0 (shift a z) →
      z 0 ≠ 0 → z 2 ≠ 0 → b + 2*(z 0 * conj (z 2) * L).re ≠ 0 := by
  by_cases hL : L = 0
  · refine ⟨1,norm_one,fun z _ _ _ => ?_⟩
    simpa [hL] using hne.resolve_right (not_not.mpr hL)
  rcases le_total 0 b with hb | hb
  · obtain ⟨a,ha,h⟩ := align L hL
    exact ⟨a,ha,fun z hz h₀ h₂ => by linarith only [hb,h z hz h₀ h₂]⟩
  · obtain ⟨a,ha,h⟩ := align (-L) (neg_ne_zero.mpr hL)
    refine ⟨a,ha,fun z hz h₀ h₂ => ?_⟩
    have hn := h z hz h₀ h₂
    rw [mul_neg,Complex.neg_re] at hn
    linarith only [hb,hn]

end BorsukParity.Phase
