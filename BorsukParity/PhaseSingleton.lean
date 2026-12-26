module

public import BorsukParity.ProjectorGeometry

@[expose] public section

/-! For disjoint supports with equal scores against the diagonal form
with entries 1, 0 and −1, one ray must be the middle axis. -/

open scoped InnerProductSpace

namespace BorsukParity.ProjectorModel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : V → E}

private theorem middle_axis (b : OrthonormalBasis (Fin 3) ℂ V) {x y : V}
    (hy : ‖y‖ = 1) (hm : b.repr y 1 = 0)
    (hd : ∀ i, b.repr x i = 0 ∨ b.repr y i = 0)
    (he : ‖b.repr x 0‖^2 - ‖b.repr x 2‖^2 = ‖b.repr y 0‖^2 - ‖b.repr y 2‖^2) :
    b.repr x 0 = 0 ∧ b.repr x 2 = 0 ∧ b.repr y 1 = 0 ∧
    b.repr y 0 ≠ 0 ∧ b.repr y 2 ≠ 0 := by
  have hs := EuclideanSpace.norm_sq_eq (b.repr y)
  rw [b.repr.norm_map,hy,Fin.sum_univ_three,hm,norm_zero] at hs
  have h₀ : b.repr y 0 ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at he hs
    rcases hd 2 with h₂ | h₂
    · rw [h₂,norm_zero] at he
      linarith only [hs,he,sq_nonneg ‖b.repr x 0‖]
    · rw [h₂,norm_zero] at hs
      norm_num at hs
  have hx := (hd 0).resolve_right h₀
  have h₂ : b.repr y 2 ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at he hs
    rw [hx,norm_zero] at he
    linarith only [hs,he,sq_nonneg ‖b.repr x 2‖]
  exact ⟨hx,(hd 2).resolve_right h₂,hm,h₀,h₂⟩

theorem axis_or_axis (h : ProjectorModel p) (b : OrthonormalBasis (Fin 3) ℂ V)
    {W : Submodule ℝ E} (ha : p (b 0) - p (b 2) ∈ Wᗮ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : p x - p y ∈ W)
    (hd : ∀ i, b.repr x i = 0 ∨ b.repr y i = 0) :
    (b.repr x 0 = 0 ∧ b.repr x 2 = 0 ∧ b.repr y 1 = 0 ∧
      b.repr y 0 ≠ 0 ∧ b.repr y 2 ≠ 0) ∨
    (b.repr y 0 = 0 ∧ b.repr y 2 = 0 ∧ b.repr x 1 = 0 ∧
      b.repr x 0 ≠ 0 ∧ b.repr x 2 ≠ 0) := by
  have hs := Submodule.inner_left_of_mem_orthogonal hw ha
  rw [inner_sub_right,inner_sub_left,inner_sub_left,
    h.gram _ (b.orthonormal.1 _) _ hx,h.gram _ (b.orthonormal.1 _) _ hx,
    h.gram _ (b.orthonormal.1 _) _ hy,h.gram _ (b.orthonormal.1 _) _ hy] at hs
  have he : ‖b.repr x 0‖^2 - ‖b.repr x 2‖^2 = ‖b.repr y 0‖^2 - ‖b.repr y 2‖^2 := by
    simp only [OrthonormalBasis.repr_apply_apply]
    linarith only [hs]
  rcases hd 1 with h₁ | h₁
  · exact Or.inr (middle_axis b hx h₁ (fun i => (hd i).symm) he.symm)
  · exact Or.inl (middle_axis b hy h₁ hd he)

end BorsukParity.ProjectorModel
