module

public import BorsukParity.ProjectionDiameter

@[expose] public section

/-! A direction can admit several spectral decompositions. Keep all
attainable endpoint labels in one compact relation. This avoids the
problem of choosing a continuous eigenbasis at a repeated eigenvalue.

Write t = r u = P − M, where P is a centered projector and M a
mixture in the opposite face. The other endpoint Q is chosen with
⟪M,Q⟫ ≥ ‖M‖². When M is a projector this forces Q = M, which makes
the two orientations agree at a change of sign. -/

open Set Metric
open scoped InnerProductSpace

namespace BorsukParity.Mixture
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {u P Q A B : E} {r s : ℝ}

/-- Closed constraints for the pure endpoint and a point on the
opposite face. The last inequality holds for every convex mixture. -/
structure Face (C : Set E) (u : E) (r : ℝ) (P Q : E) : Prop where
  bounds : r ∈ Icc (0:ℝ) 2
  left : P ∈ C
  right : Q ∈ C
  score : ⟪r • u,P⟫_ℝ = 1
  ball : ‖P - r • u‖^2 ≤ 2/3
  choice : ‖P - r • u‖^2 ≤ ⟪P - r • u,Q⟫_ℝ
  lower : ∀ X ∈ C, -1/3 ≤ ⟪P - r • u,X⟫_ℝ

variable (hn : ∀ X ∈ C, ‖X‖^2 = 2/3) (hl : ∀ X ∈ C, ∀ Y ∈ C, -1/3 ≤ ⟪X,Y⟫_ℝ)

private theorem norm_ext {x y : E} (hx : ‖x‖^2 ≤ 2/3) (hy : ‖y‖^2 ≤ 2/3)
    (h : 2/3 ≤ ⟪x,y⟫_ℝ) : x = y := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  have := sq_nonneg ‖x-y‖
  rw [norm_sub_sq_real] at this ⊢
  linarith

include hn in
private theorem upper (h : Face C u r P Q) {X : E} (hx : X ∈ C) :
    ⟪r • u,X⟫_ℝ ≤ 1 := by
  have h₁ := sq_nonneg ‖P-X‖
  have h₂ := h.lower X hx
  rw [norm_sub_sq_real,hn P h.left,hn X hx] at h₁
  rw [inner_sub_left] at h₂
  linarith

include hn hl in
private theorem lower (h : Face C u r P Q) {X : E} (hx : X ∈ C) :
    -1 ≤ ⟪r • u,X⟫_ℝ := by
  have h₁ := sq_nonneg ‖P-r • u-X‖
  rw [norm_sub_sq_real,hn X hx,inner_sub_left] at h₁
  linarith [hl P h.left X hx,h.ball]

private theorem scale {a : ℝ} (hr : 0 ≤ r) (h : r*a = 1) (h' : s*a ≤ 1) : s ≤ r := by
  have hp : 0 < a := by nlinarith
  exact le_of_mul_le_mul_right (h'.trans_eq h.symm) hp

include hn in
/-- On the same side all possible pure endpoints agree. -/
theorem same (h : Face C u r P Q) (g : Face C u s A B) : P = A := by
  have he : s = r := by
    have f := h.score
    have f' := g.score
    have i := upper hn g h.left
    have i' := upper hn h g.left
    rw [real_inner_smul_left] at f f' i i'
    exact le_antisymm (scale h.bounds.1 f i) (scale g.bounds.1 f' i')
  subst s
  have hg := h.lower A g.left
  rw [inner_sub_left,g.score] at hg
  exact norm_ext (hn _ h.left).le (hn _ g.left).le (by linarith)

include hn hl in
/-- If either sign can serve as the pure side, both sides are pure. -/
theorem opposite (h : Face C u r P Q) (g : Face C (-u) s A B) : Q = A := by
  have he : s = r := by
    have f := h.score
    have f' := g.score
    have i := lower hn hl g h.left
    have i' := lower hn hl h g.left
    simp only [real_inner_smul_left,inner_neg_left,mul_neg] at f f' i i'
    exact le_antisymm (scale h.bounds.1 f (by linarith))
      (scale (a := -⟪u,A⟫_ℝ) g.bounds.1 (by linarith) (by linarith))
  subst s
  have hs := g.score
  rw [smul_neg,inner_neg_left] at hs
  have hm : P - r • u = A := norm_ext h.ball (hn _ g.left).le
    (by rw [inner_sub_left]; linarith [hl P h.left A g.left])
  have hc := h.choice
  rw [hm,hn A g.left] at hc
  exact (norm_ext (hn _ g.left).le (hn _ h.right).le hc).symm

end BorsukParity.Mixture
