module

public import BorsukParity.ProjectorGeometry

@[expose] public section

/-! Nonvanishing of the two coefficients used to distinguish phases.
If both vanished, the three diagonal scores would be equal and sum
to zero. Symmetry would then force the whole form to vanish. -/

open scoped InnerProductSpace

namespace BorsukParity.ProjectorModel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : V → E}

theorem form_nonzero (h : ProjectorModel p) (b : OrthonormalBasis (Fin 3) ℂ V)
    {B : E} {T : V →ₗ[ℂ] V} (hn : T ≠ 0) (hs : T.IsSymmetric)
    (he : ∀ x, ‖x‖ = 1 → ⟪T x,x⟫_ℂ = (⟪B,p x⟫_ℝ:ℂ))
    (hd : ⟪B,p (b 0)⟫_ℝ = ⟪B,p (b 2)⟫_ℝ)
    (h₀ : ⟪T (b 1),b 0⟫_ℂ = 0) (h₂ : ⟪T (b 1),b 2⟫_ℂ = 0) :
    ⟪B,p (b 0)⟫_ℝ - ⟪B,p (b 1)⟫_ℝ ≠ 0 ∨ ⟪T (b 2),b 0⟫_ℂ ≠ 0 := by
  by_contra! hz
  have hsum := congrArg (fun z => ⟪B,z⟫_ℝ) (h.sum_zero b)
  simp only [Fin.sum_univ_three,inner_add_right,inner_zero_right] at hsum
  have hdiag (i : Fin 3) : ⟪T (b i),b i⟫_ℂ = 0 := by
    rw [he _ (b.orthonormal.1 i),Complex.ofReal_eq_zero]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl|rfl|rfl <;> linarith only [hz.1,hd,hsum]
  have hrev {i j : Fin 3} (hij : ⟪T (b i),b j⟫_ℂ = 0) : ⟪T (b j),b i⟫_ℂ = 0 :=
    (hs _ _).trans (inner_eq_zero_symm.mp hij)
  have hall (i j : Fin 3) : ⟪T (b i),b j⟫_ℂ = 0 := by
    fin_cases i <;> fin_cases j
    · exact hdiag 0
    · exact hrev h₀
    · exact hrev hz.2
    · exact h₀
    · exact hdiag 1
    · exact h₂
    · exact hz.2
    · exact hrev h₂
    · exact hdiag 2
  apply hn
  apply b.toBasis.ext
  intro i
  change T (b i) = 0
  have hh (j) : ⟪b j,T (b i)⟫_ℂ = 0 := (hs _ _).symm.trans (hall j i)
  simpa only [hh,zero_smul,Finset.sum_const_zero] using (b.sum_repr' (T (b i))).symm

end BorsukParity.ProjectorModel
