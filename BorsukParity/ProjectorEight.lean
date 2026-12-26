module

public import BorsukParity.PhaseBasis
public import BorsukParity.PhaseFits
public import BorsukParity.PhaseSum
public import BorsukParity.PhasePartition
public import BorsukParity.HighProjections

@[expose] public section

/-! A hyperplane projection has seven phase labels away from the
middle axis. The eighth label is a cap about that axis, separated
from its orthogonal copies by Bessel's inequality. -/

open Set Metric BorsukFormal
open scoped InnerProductSpace ComplexConjugate

namespace BorsukParity.ProjectorModel
open Phase

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : V → E} {W : Submodule ℝ E}

omit [FiniteDimensional ℂ V] in
theorem coords_continuous (b : OrthonormalBasis (Fin 3) ℂ V) :
    Continuous (fun x : V => (fun i => b.repr x i)) :=
  continuous_pi fun i => by simp only [OrthonormalBasis.repr_apply_apply]; fun_prop

theorem phase_pair (h : ProjectorModel p) (hw : 2 ≤ Module.finrank ℝ W)
    (b : OrthonormalBasis (Fin 3) ℂ V) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hd : dist (W.starProjection (p x)) (W.starProjection (p y)) ^ 2 = 2) :
    (∑ i, conj (b.repr x i) * b.repr y i) = 0 ∧ p x - p y ∈ W := by
  rw [← h.projection_diam_sq hw,sq_eq_sq₀ dist_nonneg diam_nonneg,
    h.projection_pair_iff hw hx hy] at hd
  refine ⟨?_,hd.2⟩
  have he : ⟪b.repr x,b.repr y⟫_ℂ = 0 := by rw [b.repr.inner_map_map,hd.1]
  simpa only [PiLp.inner_apply,RCLike.inner_apply'] using he

omit [FiniteDimensional ℝ E] in
private theorem middle_scores (h : ProjectorModel p)
    (b : OrthonormalBasis (Fin 3) ℂ V) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫_ℂ = 0) :
    ‖b.repr x 1‖^2 + ‖b.repr y 1‖^2 ≤ 1 := by
  obtain ⟨z,hz,_,he⟩ := h.complete_pair hx hy ho
  have hr := congrArg (fun u => ⟪p (b 1),u⟫_ℝ) he
  simp only [inner_add_right,inner_zero_right,h.gram _ (b.orthonormal.1 _) _ hx,
    h.gram _ (b.orthonormal.1 _) _ hy,h.gram _ (b.orthonormal.1 _) _ hz] at hr
  simp only [OrthonormalBasis.repr_apply_apply]
  linarith [sq_nonneg ‖⟪b 1,z⟫_ℂ‖]

theorem hyperplane_partition (h : ProjectorModel p) (hw : 2 ≤ Module.finrank ℝ W)
    (hu : Module.finrank ℝ Wᗮ = 1) :
    StrictPartition (W.starProjection '' (p '' sphere (0 : V) 1)) 8 := by
  obtain ⟨b,hb⟩ := h.phase_basis hu
  let f (x : V) := ‖b.repr x 1‖^2
  have hf : Continuous f := by unfold f; simp only [OrthonormalBasis.repr_apply_apply]; fun_prop
  let A : Option (Fin 7) → Set V
    | none => {x | 3/5 ≤ f x}
    | some j => {x | f x ≤ 3/5} ∩ {x | Fits j (fun i => b.repr x i)}
  apply h.phase_partition hw (by decide) A
  · rintro (_|j)
    · exact isClosed_le continuous_const hf
    exact (isClosed_le hf continuous_const).inter
      ((closed_fits j).preimage (coords_continuous b))
  · intro x _
    rcases le_total (f x) (3/5) with h₁|h₁
    · obtain ⟨j,hj⟩ := fits (fun i => b.repr x i)
      exact ⟨some j,h₁,hj⟩
    exact ⟨none,h₁⟩
  rintro (_|j) x hx h₁ y hy h₂ hd
  · rw [← h.projection_diam_sq hw,sq_eq_sq₀ dist_nonneg diam_nonneg,
      h.projection_pair_iff hw hx hy] at hd
    change 3/5 ≤ ‖b.repr x 1‖^2 at h₁
    change 3/5 ≤ ‖b.repr y 1‖^2 at h₂
    linarith [h.middle_scores b hx hy hd.1]
  exact hb x hx y hy hd h₁.1 h₂.1 (fits_disjoint h₁.2 h₂.2 (h.phase_pair hw b hx hy hd).1)

def RankUpper (C : Set E) (d : ℕ) : Prop :=
  ∀ W : Submodule ℝ E, Module.finrank ℝ W = d →
    StrictPartition (W.starProjection '' C) (d+1)

theorem rank_seven (h : ProjectorModel p) (he : Module.finrank ℝ E = 8) :
    RankUpper (p '' sphere (0 : V) 1) 7 := by
  intro W hw
  have hr := W.finrank_add_finrank_orthogonal
  exact h.hyperplane_partition (by omega) (by omega)

theorem Columns.eight_partition : RankUpper Columns.source 7 :=
  Columns.model.rank_seven Columns.column_dimension

end BorsukParity.ProjectorModel
