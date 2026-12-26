module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! An orthogonal expansion from a triangular action. If a symmetric
operator multiplies each generator of degree j by the same scalar modulo
lower degrees, it acts by this scalar on the orthogonal complement of
the lower degrees in degrees at most j. No distinctness of the scalars
is needed. -/

open Set Submodule
open scoped InnerProductSpace

namespace BorsukParity.Degree
noncomputable section

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ℕ → I → H)

/-- The closed subspace of degrees strictly below n. -/
def below (n : ℕ) : Submodule ℝ H :=
  (span ℝ {x | ∃ j < n, ∃ i, f j i = x}).topologicalClosure

theorem closed (n) : IsClosed (below f n : Set H) :=
  Submodule.isClosed_topologicalClosure _

instance [CompleteSpace H] (n) : CompleteSpace (below f n) :=
  (closed f n).completeSpace_coe

theorem gen {j n : ℕ} (hj : j < n) (i : I) : f j i ∈ below f n :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j,hj,i,rfl⟩)

theorem below_le {V : Submodule ℝ H} {n : ℕ} (hv : IsClosed (V : Set H))
    (hf : ∀ j < n, ∀ i, f j i ∈ V) : below f n ≤ V := by
  apply Submodule.topologicalClosure_minimal _ _ hv
  rw [Submodule.span_le]
  rintro _ ⟨j,hj,i,rfl⟩
  exact hf _ hj _

theorem mono : Monotone (below f) := by
  intro n m h
  exact below_le f (closed f m) fun _ hj => gen f (hj.trans_le h)

theorem below_zero : below f 0 = ⊥ :=
  bot_unique (below_le f (by simp) (by intro j hj; omega))

def layer (n : ℕ) : Submodule ℝ H := below f (n+1) ⊓ (below f n)ᗮ

instance [CompleteSpace H] (n) : CompleteSpace (layer f n) :=
  ((closed f (n+1)).inter (below f n).isClosed_orthogonal).completeSpace_coe

theorem layer_ortho {j k : ℕ} (h : j < k) {x y : H}
    (hx : x ∈ layer f j) (hy : y ∈ layer f k) : ⟪x,y⟫_ℝ = 0 :=
  ((below f k).mem_orthogonal y).mp hy.2 x (mono f h hx.1)

theorem ortho : OrthogonalFamily ℝ (fun i => layer f i) fun i => (layer f i).subtypeₗᵢ := by
  intro i j hij x y
  rcases lt_or_gt_of_ne hij with h|h
  · exact layer_ortho f h x.property y.property
  · exact (real_inner_comm _ _).trans (layer_ortho f h y.property x.property)

variable [CompleteSpace H]

theorem total (hd : ∀ x : H, (∀ j i, ⟪x,f j i⟫_ℝ = 0) → x = 0) :
    ⊤ ≤ (⨆ i, layer f i).topologicalClosure := by
  let V := (⨆ i, layer f i)
  have hle (j) : below f j ≤ V := by
    induction j with
    | zero => rw [below_zero]; exact bot_le
    | succ n ih =>
      intro x hx
      let P := (below f n).starProjection
      have hP : P x ∈ below f n := (below f n).starProjection_apply_mem _
      have hm : x - P x ∈ layer f n :=
        ⟨(below f (n+1)).sub_mem hx (mono f (Nat.le_succ n) hP),
          Submodule.sub_starProjection_mem_orthogonal _⟩
      have h : x - P x ∈ V := (le_iSup (layer f) n) hm
      simpa using V.add_mem h (ih hP)
  have hz : Vᗮ = ⊥ := by
    apply bot_unique
    intro x hx
    exact (Submodule.mem_bot _).mpr (hd x fun j i =>
      (V.mem_orthogonal' x).mp hx _ (hle (j+1) (gen f (Nat.lt_succ_self _) i)))
  change ⊤ ≤ V.topologicalClosure
  rw [← V.orthogonal_orthogonal_eq_closure, hz]
  intro x _
  rw [Submodule.mem_orthogonal]
  simp

variable {K : H →L[ℝ] H} {e : ℕ → ℝ}

omit [CompleteSpace H] in
theorem eigen
    (hs : ∀ x y, ⟪K x,y⟫_ℝ = ⟪x,K y⟫_ℝ)
    (ht : ∀ j i, K (f j i) - e j • f j i ∈ below f j)
    (n : ℕ) {x : H} (hx : x ∈ layer f n) : K x = e n • x := by
  let L := K - e n • ContinuousLinearMap.id ℝ H
  have hl (j) (hj : j ≤ n) (i) : L (f j i) ∈ below f n := by
    rcases hj.eq_or_lt with rfl | h
    · exact ht j i
    have h₁ := mono f h.le (ht j i)
    have h₂ := gen f h i
    have hk := (below f n).add_mem h₁ ((below f n).smul_mem (e j) h₂)
    rw [sub_add_cancel] at hk
    exact (below f n).sub_mem hk ((below f n).smul_mem (e n) h₂)
  have him : below f (n+1) ≤ (below f n).comap L.toLinearMap :=
    below_le f ((closed f n).preimage L.continuous)
      fun j hj i => hl j (Nat.lt_succ_iff.mp hj) i
  have hL : L x ∈ below f n := him hx.1
  have hLL : L (L x) ∈ below f n := him (mono f (Nat.le_succ _) hL)
  have he : ⟪L x,L x⟫_ℝ = ⟪x,L (L x)⟫_ℝ := by
    change ⟪K x - e n • x,L x⟫_ℝ = ⟪x,K (L x) - e n • L x⟫_ℝ
    rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hs]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
    (he.trans (((below f n).mem_orthogonal' x).mp hx.2 _ hLL)) : L x = 0)

/-- Parseval and the correlation formula, with the individual projections
retained for identifying the constant and linear terms. -/
theorem expansion
    (hd : ∀ x : H, (∀ j i, ⟪x,f j i⟫_ℝ = 0) → x = 0)
    (hs : ∀ x y, ⟪K x,y⟫_ℝ = ⟪x,K y⟫_ℝ)
    (ht : ∀ j i, K (f j i) - e j • f j i ∈ below f j)
    (x : H) :
    ∃ u : ℕ → H, (∀ j, u j ∈ layer f j) ∧
      (∀ j y, y ∈ layer f j → ⟪y,u j⟫_ℝ = ⟪y,x⟫_ℝ) ∧
      HasSum (fun j => ‖u j‖^2) (‖x‖^2) ∧
      HasSum (fun j => e j * ‖u j‖^2) ⟪x,K x⟫_ℝ := by
  let h := IsHilbertSum.mkInternal (layer f) (ortho f) (total f hd)
  let w := h.linearIsometryEquiv x
  let u (j) : H := w j
  have hu (j) : u j ∈ layer f j := (w j).property
  have hsum : HasSum u x := by
    have ht := h.hasSum_linearIsometryEquiv_symm (h.linearIsometryEquiv x)
    rw [LinearIsometryEquiv.symm_apply_apply] at ht
    exact ht
  have hproj (j y) (hy : y ∈ layer f j) : ⟪y,u j⟫_ℝ = ⟪y,x⟫_ℝ := by
    have he : HasSum (fun k => ⟪y,u k⟫_ℝ) ⟪y,u j⟫_ℝ := by
      refine hasSum_single j ?_
      intro k hk
      exact ortho f (Ne.symm hk) ⟨y,hy⟩ (w k)
    exact he.unique (hsum.mapL (innerSL ℝ y))
  have hin (j) : ⟪x,u j⟫_ℝ = ‖u j‖^2 := by
    rw [real_inner_comm,← hproj j _ (hu j),real_inner_self_eq_norm_sq]
  refine ⟨u,hu,hproj,?_,?_⟩
  · have hn : HasSum (fun j => ⟪x,u j⟫_ℝ) ⟪x,x⟫_ℝ := hsum.mapL (innerSL ℝ x)
    simpa only [hin, real_inner_self_eq_norm_sq] using hn
  · have hn : HasSum (fun j => ⟪x,K (u j)⟫_ℝ) ⟪x,K x⟫_ℝ :=
      (hsum.mapL K).mapL (innerSL ℝ x)
    simpa only [fun j => eigen f hs ht j (hu j), real_inner_smul_right, hin] using hn

end
end BorsukParity.Degree
