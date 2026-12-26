module

public import BorsukParity.AffineLoss
public import BorsukParity.Strata
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! A Lipschitz atlas for the centered projectors. On a chart with
nonzero coordinate i, rescale the representative so that coordinate i
is one. The two remaining complex coordinates give four real parameters.
Normalization is uniformly Lipschitz here since all norms are at least one. -/

open Set Metric InnerProductSpace BorsukFormal
open scoped InnerProductSpace NNReal

namespace BorsukParity.ProjectorModel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : V → E}

private noncomputable def unitRep (x : V) := (‖x‖ : ℂ)⁻¹ • x

private theorem unitRep_norm {x : V} (hx : 1 ≤ ‖x‖) : ‖unitRep x‖ = 1 := by
  unfold unitRep
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (by linarith)

private theorem unitRep_scale {x : V} (hx : 1 ≤ ‖x‖) : (‖x‖ : ℂ) • unitRep x = x := by
  unfold unitRep
  rw [smul_smul, mul_inv_cancel₀, one_smul]
  exact_mod_cast (show ‖x‖ ≠ 0 by linarith)

private theorem unitRep_dist {x y : V} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    dist (unitRep x) (unitRep y) ≤ 2 * dist x y := by
  let z := (‖x‖ : ℂ) • unitRep y
  have hz : dist y z ≤ dist x y := by
    unfold z
    conv_lhs => lhs; rw [← unitRep_scale hy]
    rw [dist_eq_norm, ← sub_smul, norm_smul, unitRep_norm hy, mul_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le y x).trans_eq (by rw [dist_eq_norm, norm_sub_rev])
  have he : ‖x‖ * dist (unitRep x) (unitRep y) = dist x z := by
    unfold z
    have hs := norm_smul (‖x‖:ℂ) (unitRep x - unitRep y)
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), smul_sub, unitRep_scale hx] at hs
    rw [dist_eq_norm, dist_eq_norm]
    exact hs.symm
  exact (le_mul_of_one_le_left dist_nonneg hx).trans
    (he.trans_le ((dist_triangle x y z).trans (by linarith)))

private theorem projector_lip (h : ProjectorModel p) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dist (p x) (p y) ≤ 2 * dist x y := by
  have hle : dist (p x) (p y)^2 ≤ 2 * dist x y ^ 2 := by
    rw [h.dist_sq hx hy, dist_eq_norm, norm_sub_sq (𝕜 := ℂ), hx, hy]
    change _ ≤ 2 * ((1 : ℝ) ^ 2 - 2 * (⟪x,y⟫_ℂ).re + 1 ^ 2)
    nlinarith [sq_nonneg (1 - ‖⟪x,y⟫_ℂ‖), Complex.re_le_norm ⟪x,y⟫_ℂ]
  apply le_of_sq_le_sq _ (by positivity)
  linarith [sq_nonneg (dist x y)]

private theorem projective_invariance (h : ProjectorModel p) {x : V} (hx : ‖x‖ = 1)
    {a : ℂ} (ha : ‖a • x‖ = 1) : p (a • x) = p x := by
  rw [norm_smul, hx, mul_one] at ha
  have he := h.dist_sq hx (show ‖a • x‖ = 1 by rw [norm_smul, hx, ha, one_mul])
  rw [inner_smul_right, inner_self_eq_one_of_norm_eq_one hx, mul_one, ha] at he
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using he))).symm

variable [FiniteDimensional ℂ V]

/-- A single Lipschitz chart covers all lines with nonzero score on e. -/
private theorem chart (h : ProjectorModel p) {e : V} (he : ‖e‖ = 1) :
    ∃ (f : (Fin 4 → ℝ) → E) (L : ℝ≥0), LipschitzWith L f ∧
      (∀ z, f z ∈ p '' sphere (0 : V) 1) ∧
      ∀ x : V, ‖x‖ = 1 → ⟪e,x⟫_ℂ ≠ 0 → ∃ z, f z = p x := by
  let W := (ℂ ∙ e)ᗮ
  let : Fact (Module.finrank ℂ V = 2+1) := ⟨h.dim⟩
  have hW : Module.finrank ℂ W = 2 :=
    Submodule.finrank_orthogonal_span_singleton (n := 2) (by intro h0; simp [h0] at he)
  have hdim : Module.finrank ℝ (Fin 4 → ℝ) = Module.finrank ℝ W := by
    rw [finrank_real_of_complex W, hW]
    simp
  let A : (Fin 4 → ℝ) ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq _ _ hdim
  let B := A.toLinearMap.toContinuousLinearMap
  let g (z : Fin 4 → ℝ) := e + (A z : V)
  have hg (z : Fin 4 → ℝ) : 1 ≤ ‖g z‖ := by
    have h0 : ⟪e,(A z : V)⟫_ℂ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (A z).property
    have hh := norm_inner_le_norm e (g z) (𝕜 := ℂ)
    unfold g at hh
    rwa [inner_add_right, h0, add_zero, inner_self_eq_one_of_norm_eq_one he,
      norm_one, he, one_mul] at hh
  refine ⟨fun z => p (unitRep (g z)), 4 * ‖B‖₊, ?_,
    fun z => ⟨_,by simpa using unitRep_norm (hg z), rfl⟩, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hl : dist (g x) (g y) ≤ ‖B‖₊ * dist x y := by
      unfold g
      rw [dist_add_left]
      exact B.lipschitzWith.dist_le_mul x y
    have hu := unitRep_dist (hg x) (hg y)
    have hp := h.projector_lip (unitRep_norm (hg x)) (unitRep_norm (hg y))
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    linarith
  intro x hx hn
  let c := (⟪e,x⟫_ℂ)⁻¹
  have hw : c • x - e ∈ W := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_right, inner_smul_right, inner_self_eq_one_of_norm_eq_one he]
    exact sub_eq_zero.mpr (inv_mul_cancel₀ hn)
  obtain ⟨z, hz⟩ := A.surjective ⟨_,hw⟩
  have heq : g z = c • x := by simp [g,hz]
  refine ⟨z, ?_⟩
  have hs := unitRep_norm (hg z)
  change p (unitRep (g z)) = p x
  unfold unitRep at hs ⊢
  rw [heq,smul_smul] at hs ⊢
  exact h.projective_invariance hx hs

/-- Three globally Lipschitz charts with four real parameters. -/
theorem atlas (h : ProjectorModel p) :
    ∃ (f : Fin 3 → (Fin 4 → ℝ) → E) (L : Fin 3 → ℝ≥0), (∀ i, LipschitzWith (L i) (f i)) ∧
      (∀ i z, f i z ∈ p '' sphere (0 : V) 1) ∧
      ∀ x ∈ p '' sphere (0 : V) 1, ∃ i z, f i z = x := by
  let b := (stdOrthonormalBasis ℂ V).reindex (finCongr h.dim)
  choose f L hf hm hv using fun i => h.chart (b.orthonormal.1 i)
  refine ⟨f,L,hf,hm,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hx' : ‖x‖ = 1 := by simpa using hx
  have hn : ∃ i, ⟪b i,x⟫_ℂ ≠ 0 := by
    by_contra! he
    have h0 := b.sum_repr' x
    simp [he] at h0
    simp [← h0] at hx'
  obtain ⟨i,hi⟩ := hn
  exact ⟨i,hv i x hx' hi⟩

/-- A single neighbor in any Lipschitz image has four chart parameters. -/
theorem singleton_parameters (h : ProjectorModel p) {G : Type*} [MetricSpace G]
    {g : E → G} {K : ℝ≥0} (hg : LipschitzWith K g) {S : Set (Fin 1 → G)}
    (hs : ∀ y ∈ S, y 0 ∈ g '' (p '' sphere (0 : V) 1)) : AdmitsParameters S 4 := by
  obtain ⟨f,L,hL,_,hf⟩ := h.atlas
  let i (n : ℕ) := (⟨n%3,by omega⟩ : Fin 3)
  refine ⟨fun _ => univ, fun n z _ => g (f (i n) z), ?_, ?_⟩
  · intro n
    refine ⟨K * L (i n), LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x _ y _
    apply (dist_pi_le_iff (by positivity)).mpr
    exact fun _ => (hg.comp (hL (i n))).dist_le_mul x y
  intro y hy
  obtain ⟨x,hx,he⟩ := hs y hy
  obtain ⟨j,z,rfl⟩ := hf x hx
  have hi : i j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  refine mem_iUnion.mpr ⟨j.val,z,mem_univ _,?_⟩
  funext a
  change g (f (i j.val) z) = y a
  rw [hi,he,Subsingleton.elim a 0]

end BorsukParity.ProjectorModel
