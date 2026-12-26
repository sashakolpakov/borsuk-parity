module

public import BorsukParity.ProjectorEight
public import BorsukParity.PhaseAxes
public import BorsukParity.PhaseMix
public import BorsukParity.PhaseForm
public import BorsukParity.PhaseBlock
public import BorsukParity.PhaseSingleton
public import BorsukParity.PhasePatch
public import BorsukParity.PhaseShift

@[expose] public section

/-! Seven pieces for two omitted coordinates. A coupling to the middle
axis permits a change of basis. Otherwise rotate the first coordinate
so that the middle axis is safe in the cell centered at phase zero.
A compactness argument then puts a neighborhood of that axis in this
cell and removes it from the other six. -/

open Set Metric BorsukFormal
open scoped InnerProductSpace ComplexConjugate

namespace BorsukParity.ProjectorModel
open Phase

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : V → E} {W : Submodule ℝ E}

private theorem seven_of_basis (h : ProjectorModel p) (hw : 2 ≤ Module.finrank ℝ W)
    (b : OrthonormalBasis (Fin 3) ℂ V)
    (hb : ∀ x : V, ‖x‖ = 1 → ∀ y : V, ‖y‖ = 1 → p x - p y ∈ W →
      (∀ i, b.repr x i = 0 ∨ b.repr y i = 0) → False) :
    StrictPartition (W.starProjection '' (p '' sphere (0 : V) 1)) 7 := by
  refine h.phase_partition hw (Fintype.card_fin 7)
    (fun j => {x | Fits j (fun i => b.repr x i)})
    (fun j => (closed_fits j).preimage (coords_continuous b))
    (fun x _ => fits _) ?_
  intro j x hx fx y hy fy hd
  obtain ⟨ho,hm⟩ := h.phase_pair hw b hx hy hd
  exact hb x hx y hy hm (fits_disjoint fx fy ho)

omit [FiniteDimensional ℂ V] in
private theorem middle_fits (b : OrthonormalBasis (Fin 3) ℂ V)
    {a : ℂ} {x : V} (hx : ‖x‖ = 1)
    (h0 : b.repr x 0 = 0) (h2 : b.repr x 2 = 0) :
    Fits 0 (shift a (fun i => b.repr x i)) := by
  have hn := EuclideanSpace.norm_sq_eq (b.repr x)
  simp [b.repr.norm_map,hx,Fin.sum_univ_three,h0,h2] at hn
  have hm : ‖b.repr x 1‖ = 1 := by nlinarith [norm_nonneg (b.repr x 1)]
  refine ⟨0,0,by norm_num [Window],b.repr x 1,hm,?_⟩
  simp [shift,h0,h2,hm,phase]

private theorem seven_of_shift (h : ProjectorModel p) (hw : 2 ≤ Module.finrank ℝ W)
    (b : OrthonormalBasis (Fin 3) ℂ V) (ha : p (b 0) - p (b 2) ∈ Wᗮ)
    {a : ℂ} (hu : ‖a‖ = 1)
    (hs : ∀ x : V, ‖x‖ = 1 → b.repr x 1 = 0 → b.repr x 0 ≠ 0 → b.repr x 2 ≠ 0 →
      Fits 0 (shift a (fun i => b.repr x i)) → p (b 1) - p x ∉ W) :
    StrictPartition (W.starProjection '' (p '' sphere (0 : V) 1)) 7 := by
  let f (x : V) := ‖b.repr x 0‖ + ‖b.repr x 2‖
  have hf : Continuous f := by unfold f; simp only [OrthonormalBasis.repr_apply_apply]; fun_prop
  refine h.phase_patch hw (fun j => {x | Fits j (shift a (fun i => b.repr x i))})
    (fun j => (closed_shift j a).preimage (coords_continuous b))
    (fun x _ => fits _) f hf ?_ ?_
  · intro x hx he
    have hn := norm_nonneg (b.repr x 0)
    have hn' := norm_nonneg (b.repr x 2)
    unfold f at he
    exact middle_fits b hx (norm_eq_zero.mp (by linarith)) (norm_eq_zero.mp (by linarith))
  intro j x hx fx y hy fy hd hall
  obtain ⟨ho,hm⟩ := h.phase_pair hw b hx hy hd
  have hij := shifted_disjoint hu fx fy ho
  rcases h.axis_or_axis b ha hx hy hm hij with
    ⟨z,t,e,h0,h2⟩|⟨z,t,e,h0,h2⟩
  · have hx0 : f x = 0 := by simp [f,z,t]
    obtain rfl := hall.resolve_right (fun ht => ht.1 hx0)
    have he : p x = p (b 1) := h.axis_projector b hx
      (fun i hi => by fin_cases i; exact z; exact (hi rfl).elim; exact t)
    rw [he] at hm
    exact hs y hy e h0 h2 fy hm
  · have hy0 : f y = 0 := by simp [f,z,t]
    obtain rfl := hall.resolve_right (fun ht => ht.2 hy0)
    have he : p y = p (b 1) := h.axis_projector b hy
      (fun i hi => by fin_cases i; exact z; exact (hi rfl).elim; exact t)
    rw [he] at hm
    exact hs x hx e h0 h2 fx (by simpa only [neg_sub] using W.neg_mem hm)

theorem codim_two_partition (h : ProjectorModel p) (hw : 2 ≤ Module.finrank ℝ W)
    (hu : Module.finrank ℝ Wᗮ = 2) :
    StrictPartition (W.starProjection '' (p '' sphere (0 : V) 1)) 7 := by
  obtain ⟨b,B,ha,hb,hne,hd⟩ := h.omitted_axes hu
  obtain ⟨T,hn,hs,he⟩ := h.score_form hne
  by_cases hm : ⟪T (b 1),b 0⟫_ℂ ≠ 0 ∨ ⟪T (b 1),b 2⟫_ℂ ≠ 0
  · obtain ⟨c,hc⟩ := h.mix_basis b ha hb hs he hm
    exact h.seven_of_basis hw c hc
  push Not at hm
  have hpair := h.form_nonzero b hn hs he hd hm.1 hm.2
  obtain ⟨a,hunit,hsep⟩ := shift_exists _ _ hpair
  refine h.seven_of_shift hw b ha hunit ?_
  intro x hx h1 h0 h2 fx hmem
  have hz := Submodule.inner_left_of_mem_orthogonal hmem hb
  rw [inner_sub_right,block_score b hs he hd hx h1] at hz
  exact hsep _ fx h0 h2 (by linarith)

theorem rank_six (h : ProjectorModel p) (he : Module.finrank ℝ E = 8) :
    RankUpper (p '' sphere (0 : V) 1) 6 := by
  intro W hw
  have hr := W.finrank_add_finrank_orthogonal
  exact h.codim_two_partition (by omega) (by omega)

theorem Columns.seven_partition : RankUpper Columns.source 6 :=
  Columns.model.rank_six Columns.column_dimension

end BorsukParity.ProjectorModel
