module

public import BorsukParity.AffineProjectors
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! The centered rank-one geometry of §25 in an isometric model.
The source coordinates can be chosen arbitrarily provided they realize
the Hilbert–Schmidt Gram matrix of Pₓ − I/3 and span the source. -/

open Set Metric InnerProductSpace BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity

variable {V E G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Isometric coordinates for centered projectors over complex dimension three.
Only the values of `p` on the unit sphere matter. -/
structure ProjectorModel (p : V → E) : Prop where
  dim : Module.finrank ℂ V = 3
  gram : ∀ x, ‖x‖ = 1 → ∀ y, ‖y‖ = 1 → ⟪p x, p y⟫_ℝ = ‖⟪x, y⟫_ℂ‖^2 - 1/3
  full : Submodule.span ℝ (p '' sphere (0 : V) 1) = ⊤

namespace ProjectorModel

variable {p : V → E} {x y : V} {u v : E} {A B : V →ₗ[ℂ] V}

/-- The centered rank-one operator on the complex vector space. -/
noncomputable def Q (x : V) : V →ₗ[ℂ] V :=
  (rankOne ℂ x x).toLinearMap - (1/3 : ℂ) • LinearMap.id

omit [FiniteDimensional ℂ V] in
theorem Q_apply (x z : V) : Q x z = ⟪x, z⟫_ℂ • x - (1/3 : ℂ) • z := by
  simp [Q]

/-- The real score against a centered lift is a traceless Hermitian form. -/
private structure Rep (p : V → E) (u : E) (A : V →ₗ[ℂ] V) : Prop where
  symm : A.IsSymmetric
  trace : LinearMap.trace ℂ V A = 0
  eval : ∀ x, ‖x‖ = 1 → ⟪A x, x⟫_ℂ = (⟪u, p x⟫_ℝ : ℂ)

/-- Unit lifts give self-adjoint traceless operators with the required scores. -/
theorem Q_props (hd : Module.finrank ℂ V = 3) (hx : ‖x‖ = 1) :
    (Q x).IsSymmetric ∧ LinearMap.trace ℂ V (Q x) = 0 ∧
    ∀ z, ‖z‖ = 1 → ⟪Q x z,z⟫_ℂ = ((‖⟪x,z⟫_ℂ‖^2 - 1/3 : ℝ) : ℂ) := by
  have hid : (LinearMap.id : V →ₗ[ℂ] V).IsSymmetric := fun _ _ => rfl
  refine ⟨(isSymmetric_rankOne_self x).sub (hid.smul (by simp [map_ofNat])), ?_, ?_⟩
  · rw [Q, map_sub, map_smul, trace_rankOne, LinearMap.trace_id, hd,
      inner_self_eq_one_of_norm_eq_one hx]
    norm_num
  intro z hz
  rw [Q_apply, inner_sub_left, inner_smul_left, inner_smul_left,
    inner_self_eq_one_of_norm_eq_one hz, mul_comm _ ⟪x,z⟫_ℂ, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  simp [map_ofNat]

private theorem rep_Q (h : ProjectorModel p) (hx : ‖x‖ = 1) : Rep p (p x) (Q x) := by
  obtain ⟨hs,ht,he⟩ := Q_props h.dim hx
  exact ⟨hs, ht, fun z hz => by rw [he z hz, h.gram x hx z hz]⟩

section

omit [FiniteDimensional ℂ V]

private theorem Rep.add (hu : Rep p u A) (hv : Rep p v B) : Rep p (u+v) (A+B) := by
  refine ⟨hu.symm.add hv.symm, by rw [map_add, hu.trace, hv.trace, add_zero], ?_⟩
  intro z hz
  rw [LinearMap.add_apply, inner_add_left, inner_add_left, hu.eval z hz, hv.eval z hz,
    Complex.ofReal_add]

private theorem Rep.sub (hu : Rep p u A) (hv : Rep p v B) : Rep p (u-v) (A-B) := by
  refine ⟨hu.symm.sub hv.symm, by rw [map_sub, hu.trace, hv.trace, sub_zero], ?_⟩
  intro z hz
  rw [LinearMap.sub_apply, inner_sub_left, inner_sub_left, hu.eval z hz, hv.eval z hz,
    Complex.ofReal_sub]

private theorem Rep.smul (hu : Rep p u A) (a : ℝ) : Rep p (a • u) ((a : ℂ) • A) := by
  refine ⟨hu.symm.smul (by simp), by rw [map_smul, hu.trace, smul_zero], ?_⟩
  intro z hz
  rw [LinearMap.smul_apply, inner_smul_left, real_inner_smul_left, hu.eval z hz]
  simp

end

private theorem exists_rep (h : ProjectorModel p) (a : E) :
    ∃ A, Rep p a A := by
  have ha : a ∈ Submodule.span ℝ (p '' sphere (0 : V) 1) := h.full.symm ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem _ ht =>
    obtain ⟨z, hz, rfl⟩ := ht
    exact ⟨_, h.rep_Q (by simpa using hz)⟩
  | zero => exact ⟨0, fun _ _ => by simp, by simp, fun _ _ => by simp⟩
  | add _ _ _ _ iu iv =>
    obtain ⟨_, hu⟩ := iu
    obtain ⟨_, hv⟩ := iv
    exact ⟨_, hu.add hv⟩
  | smul r _ _ iu =>
    obtain ⟨_, hu⟩ := iu
    exact ⟨_, hu.smul r⟩

omit [FiniteDimensional ℂ V] in
private theorem Rep.eq_zero (hu : Rep p u A) (h : ProjectorModel p) (ha : A = 0) : u = 0 := by
  subst A
  have htop : u ∈ Submodule.span ℝ (p '' sphere (0 : V) 1) := by rw [h.full]; trivial
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  suffices ∀ w ∈ Submodule.span ℝ (p '' sphere (0 : V) 1), ⟪u, w⟫_ℝ = 0 from this u htop
  clear htop
  intro w htop
  induction htop using Submodule.span_induction with
  | mem _ ht =>
    obtain ⟨z, hz, rfl⟩ := ht
    simpa using (hu.eval z (by simpa using hz)).symm
  | zero => simp
  | add _ _ _ _ iu iv => rw [inner_add_right, iu, iv, add_zero]
  | smul r _ _ iu => rw [real_inner_smul_right, iu, mul_zero]

/-- A nonzero omitted direction yields a nonzero Hermitian form. -/
theorem score_form (h : ProjectorModel p) (hu : u ≠ 0) :
    ∃ T : V →ₗ[ℂ] V, T ≠ 0 ∧ T.IsSymmetric ∧
      ∀ x, ‖x‖ = 1 → ⟪T x,x⟫_ℂ = (⟪u,p x⟫_ℝ : ℂ) := by
  obtain ⟨T,he⟩ := h.exists_rep u
  exact ⟨T,fun ht => hu (he.eq_zero h ht),he.symm,he.eval⟩

omit [FiniteDimensional ℂ V] in
theorem norm_sq (h : ProjectorModel p) (hx : ‖x‖ = 1) : ‖p x‖^2 = 2/3 := by
  rw [← real_inner_self_eq_norm_sq, h.gram x hx x hx, inner_self_eq_one_of_norm_eq_one hx,
    norm_one]
  norm_num

omit [FiniteDimensional ℂ V] in
theorem dist_sq (h : ProjectorModel p) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dist (p x) (p y)^2 = 2 * (1 - ‖⟪x,y⟫_ℂ‖^2) := by
  rw [dist_eq_norm, norm_sub_sq_real, h.norm_sq hx, h.norm_sq hy, h.gram x hx y hy]
  ring

omit [FiniteDimensional ℂ V] in
theorem continuous_on_sphere (h : ProjectorModel p) :
    ContinuousOn p (sphere (0 : V) 1) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε/2, by positivity, ?_⟩
  intro y hy hyx
  have hnx : ‖x‖ = 1 := by simpa using hx
  have hny : ‖y‖ = 1 := by simpa using hy
  have hle : dist (p y) (p x)^2 ≤ 2 * dist y x ^ 2 := by
    rw [h.dist_sq hny hnx, dist_eq_norm, norm_sub_sq (𝕜 := ℂ), hnx, hny]
    change _ ≤ 2 * ((1 : ℝ) ^ 2 - 2 * (⟪y,x⟫_ℂ).re + 1 ^ 2)
    nlinarith [sq_nonneg (1 - ‖⟪y,x⟫_ℂ‖), Complex.re_le_norm ⟪y,x⟫_ℂ]
  nlinarith [sq_nonneg (dist y x), dist_nonneg (x := y) (y := x)]

theorem compact (h : ProjectorModel p) : IsCompact (p '' sphere (0 : V) 1) := by
  have := FiniteDimensional.proper ℂ V
  exact (isCompact_sphere _ _).image_of_continuousOn h.continuous_on_sphere

theorem diam_sq (h : ProjectorModel p) : diam (p '' sphere (0 : V) 1) ^ 2 = 2 := by
  have hu : diam (p '' sphere (0 : V) 1) ≤ Real.sqrt 2 := by
    apply diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    apply Real.le_sqrt_of_sq_le
    rw [h.dist_sq (by simpa using hz) (by simpa using hw)]
    nlinarith [sq_nonneg ‖⟪z,w⟫_ℂ‖]
  let b := (stdOrthonormalBasis ℂ V).reindex (finCongr h.dim)
  have hm (i : Fin 3) : p (b i) ∈ p '' sphere (0 : V) 1 :=
    ⟨_, by simp, rfl⟩
  have hl := pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem h.compact.isBounded
    (hm 0) (hm 1)) 2
  rw [h.dist_sq (b.orthonormal.1 _) (b.orthonormal.1 _),
    b.orthonormal.inner_eq_zero (show (0 : Fin 3) ≠ 1 by decide), norm_zero] at hl
  nlinarith [pow_le_pow_left₀ diam_nonneg hu 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

omit [FiniteDimensional ℂ V] in
private theorem eigenvalue_zero (hd : Module.finrank ℂ V = 3) (x y : V) :
    Module.End.HasEigenvalue (Q x - Q y) 0 := by
  let L := (innerSL ℂ x).toLinearMap.prod (innerSL ℂ y).toLinearMap
  have hne : LinearMap.ker L ≠ ⊥ := by
    intro he
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    rw [hd, Module.finrank_prod, Module.finrank_self] at hle
    norm_num at hle
  rw [ne_eq, Submodule.eq_bot_iff] at hne
  push Not at hne
  obtain ⟨z, hz, hz'⟩ := hne
  have hx : ⟪x,z⟫_ℂ = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hz)
  have hy : ⟪y,z⟫_ℂ = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hz)
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := z)
  exact ⟨Module.End.mem_eigenspace_iff.mpr (by simp [Q_apply, hx, hy]), hz'⟩

private theorem difference_decomposition (hd : Module.finrank ℂ V = 3)
    (hA : A.IsSymmetric) (ht : LinearMap.trace ℂ V A = 0)
    (hz : Module.End.HasEigenvalue A 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℂ V, ∃ r : ℝ,
      A = (r : ℂ) • (Q (b 0) - Q (b 2)) := by
  let b := hA.eigenvectorBasis hd
  let μ := hA.eigenvalues hd
  have htr : μ 0 + μ 1 + μ 2 = 0 := by
    rw [← Fin.sum_univ_three, ← hA.re_trace_eq_sum_eigenvalues hd, ht, map_zero]
  have h1 : μ 1 = 0 := by
    obtain ⟨i,hi⟩ := hA.exists_eigenvalues_eq hd hz
    have hz' : μ i = 0 := Complex.ofReal_eq_zero.mp hi
    have ha : μ 1 ≤ μ 0 := hA.eigenvalues_antitone hd (by decide)
    have hb : μ 2 ≤ μ 1 := hA.eigenvalues_antitone hd (by decide)
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;> linarith
  have h2 : μ 2 = -μ 0 := by linarith
  have hi (i : Fin 3) : A (b i) = (μ i : ℂ) • b i := hA.apply_eigenvectorBasis hd i
  have hb (i j : Fin 3) : ⟪b i,b j⟫_ℂ = if i = j then 1 else 0 := by
    split
    · subst j
      exact inner_self_eq_one_of_norm_eq_one (b.orthonormal.1 _)
    · exact b.orthonormal.inner_eq_zero ‹_›
  refine ⟨b, μ 0, b.toBasis.ext ?_⟩
  intro i
  change A (b i) = ((μ 0 : ℂ) • (Q (b 0) - Q (b 2))) (b i)
  rw [hi, LinearMap.smul_apply, LinearMap.sub_apply, Q_apply, Q_apply, sub_sub_sub_cancel_right,
    hb, hb]
  fin_cases i <;> simp [h1, h2]

/-- Every difference is parallel to a difference between orthogonal projectors. -/
theorem parallel (h : ProjectorModel p) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ z ∈ p '' sphere (0 : V) 1, ∃ w ∈ p '' sphere (0 : V) 1,
      dist z w = diam (p '' sphere (0 : V) 1) ∧ ∃ r : ℝ, p x - p y = r • (z - w) := by
  have hr := (h.rep_Q hx).sub (h.rep_Q hy)
  obtain ⟨b,r,he⟩ := difference_decomposition h.dim hr.symm hr.trace (eigenvalue_zero h.dim x y)
  refine ⟨p (b 0), ⟨_, by simp, rfl⟩, p (b 2), ⟨_, by simp, rfl⟩, ?_, r, ?_⟩
  · have hd := h.dist_sq (b.orthonormal.1 0) (b.orthonormal.1 2)
    rw [b.orthonormal.inner_eq_zero (by decide), norm_zero] at hd
    exact (sq_eq_sq₀ dist_nonneg diam_nonneg).mp (by rw [hd, h.diam_sq]; norm_num)
  · apply sub_eq_zero.mp
    have hb := (h.rep_Q (b.orthonormal.1 0)).sub (h.rep_Q (b.orthonormal.1 2))
    exact (hr.sub (hb.smul r)).eq_zero h (sub_eq_zero.mpr he)

private theorem Rep.extremum (hu : Rep p u A) (hx : ‖x‖ = 1)
    (he : (∀ z, ‖z‖ = 1 → ⟪u, p x⟫_ℝ ≤ ⟪u, p z⟫_ℝ) ∨
          (∀ z, ‖z‖ = 1 → ⟪u, p z⟫_ℝ ≤ ⟪u, p x⟫_ℝ)) :
    A x = (⟪u, p x⟫_ℝ : ℂ) • x := by
  have := FiniteDimensional.complete ℂ V
  let S : V →L[ℂ] V := hu.symm.toSelfAdjoint
  have hs : IsSelfAdjoint S := hu.symm.toSelfAdjoint.property
  have heval (z : V) (hz : ‖z‖ = 1) : S.reApplyInnerSelf z = ⟪u, p z⟫_ℝ := by
    change RCLike.re ⟪A z,z⟫_ℂ = _
    rw [hu.eval z hz]
    rfl
  have hex : IsExtrOn S.reApplyInnerSelf (sphere 0 ‖x‖) x := by
    rw [hx]
    rcases he with hmin | hmax
    · left
      intro z hz
      have hn : ‖z‖ = 1 := by simpa using hz
      change S.reApplyInnerSelf x ≤ S.reApplyInnerSelf z
      rw [heval x hx, heval z hn]
      exact hmin z hn
    · right
      intro z hz
      have hn : ‖z‖ = 1 := by simpa using hz
      change S.reApplyInnerSelf z ≤ S.reApplyInnerSelf x
      rw [heval x hx, heval z hn]
      exact hmax z hn
  have ha := hs.eq_smul_self_of_isLocalExtrOn hex.isLocalExtrOn
  rw [ContinuousLinearMap.rayleighQuotient, heval x hx, hx, one_pow, div_one] at ha
  exact ha

private theorem zero_of_vanish (hd : Module.finrank ℂ V = 3)
    (hA : A.IsSymmetric) (ht : LinearMap.trace ℂ V A = 0)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫_ℂ = 0)
    (hax : A x = 0) (hay : A y = 0) : A = 0 := by
  let s : Set (Fin 3) := {0, 1}
  let f : Fin 3 → V := fun i => if i = 0 then x else y
  have hf : Orthonormal ℂ (s.domRestrict f) := by
    constructor
    · rintro ⟨i,hi⟩
      simp [Set.domRestrict, f, apply_ite norm, hx, hy]
    · rintro ⟨i,hi⟩ ⟨j,hj⟩ hij
      have hn : i ≠ j := fun e => hij (Subtype.ext e)
      simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        simp_all [Set.domRestrict, f, inner_eq_zero_symm.mp hxy]
  obtain ⟨b,hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq
    (by rw [Fintype.card_fin, hd])
  have h0 : A (b 0) = 0 := by rw [hb 0 (by simp [s])]; simpa [f] using hax
  have h1 : A (b 1) = 0 := by rw [hb 1 (by simp [s])]; simpa [f] using hay
  rw [LinearMap.trace_eq_sum_inner A b, Fin.sum_univ_three] at ht
  simp only [h0, h1, inner_zero_right, zero_add] at ht
  have h2 := b.sum_repr' (A (b 2))
  rw [Fin.sum_univ_three, ← hA (b 0), ← hA (b 1), h0, h1, ht] at h2
  simp only [inner_zero_left, zero_smul, add_zero] at h2
  apply b.toBasis.ext
  intro i
  change A (b i) = 0
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2.symm

private theorem scalar_of_extrema (h : ProjectorModel p) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hu : Rep p u A) {α β : ℝ} (hα : A x = (α : ℂ) • x) (hβ : A y = (β : ℂ) • y)
    (hne : α ≠ β) :
    ∃ t : ℝ, ((α-β)/2) • (p x-p y) - u = t • (p x+p y) := by
  have hxy : ⟪x,y⟫_ℂ = 0 := by
    have he := hu.symm x y
    rw [hα, hβ, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at he
    have hne' : (α : ℂ) - (β : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    exact (mul_eq_zero.mp (by rw [sub_mul, he, sub_self] :
      ((α : ℂ) - (β : ℂ)) * ⟪x,y⟫_ℂ = 0)).resolve_left hne'
  let δ := (α-β)/2
  let t := 3*(δ-α)
  have hr := (((h.rep_Q hx).sub (h.rep_Q hy)).smul δ).sub hu
  have hb := hr.sub (((h.rep_Q hx).add (h.rep_Q hy)).smul t)
  refine ⟨t, sub_eq_zero.mp (hb.eq_zero h ?_)⟩
  apply zero_of_vanish h.dim hb.symm hb.trace hx hy hxy
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      Q_apply, inner_self_eq_one_of_norm_eq_one hx, inner_eq_zero_symm.mp hxy, hα,
      zero_smul, zero_sub, ← neg_smul, ← sub_smul, ← add_smul, ← mul_smul]
    simp only [δ, t, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    convert zero_smul ℂ x using 2
    ring
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      Q_apply, inner_self_eq_one_of_norm_eq_one hy, hxy, hβ,
      zero_smul, zero_sub, ← neg_smul, ← sub_smul, ← add_smul, ← mul_smul]
    simp only [δ, t, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    convert zero_smul ℂ y using 2
    ring

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
  {T : E →ₗ[ℝ] G} {D : ℝ}

/-- The image diameter exposes opposite extrema of a traceless Hermitian
form. In three complex dimensions, the value on the orthogonal complement
is forced by trace, giving the scalar identity of §25. -/
theorem diameter_scalar (h : ProjectorModel p) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hD : 0 < D) (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (he : dist (T (p x)) (T (p y)) = D) :
    ∃ t : ℝ, projectorDefect T (D^2/2) (p x-p y) = t • (p x+p y) := by
  let u := LinearMap.adjoint T (T (p x-p y))
  have hn : ‖T (p x-p y)‖ = D := by rw [map_sub, ← dist_eq_norm, he]
  have hdif : ⟪u,p x⟫_ℝ - ⟪u,p y⟫_ℝ = D^2 := by
    rw [← inner_sub_right]
    unfold u
    rw [LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, hn]
  have hle (z : V) (hz : ‖z‖ = 1) (w : V) (hw : ‖w‖ = 1) :
      ⟪u,p z⟫_ℝ - ⟪u,p w⟫_ℝ ≤ D^2 := by
    have hm (v : V) (hv : ‖v‖ = 1) : T (p v) ∈ T '' (p '' sphere (0 : V) 1) :=
      ⟨_, ⟨v, by simpa using hv, rfl⟩, rfl⟩
    have hb := (h.compact.image T.continuous_of_finiteDimensional).isBounded
    have hzw := (dist_le_diam_of_mem hb (hm z hz) (hm w hw)).trans_eq hd
    rw [← inner_sub_right]
    unfold u
    rw [LinearMap.adjoint_inner_left]
    apply (real_inner_le_norm _ _).trans
    rw [hn, map_sub, ← dist_eq_norm, sq]
    exact mul_le_mul_of_nonneg_left hzw hD.le
  obtain ⟨A,ha⟩ := h.exists_rep u
  have hα := ha.extremum hx (.inr (fun z hz => by linarith [hle z hz y hy]))
  have hβ := ha.extremum hy (.inl (fun z hz => by linarith [hle x hx z hz]))
  have hne : ⟪u,p x⟫_ℝ ≠ ⟪u,p y⟫_ℝ := sub_ne_zero.mp (by rw [hdif]; positivity)
  have hr := h.scalar_of_extrema hx hy ha hα hβ hne
  rw [hdif] at hr
  exact hr

/-- Affine images of the complex projective plane satisfy the dimension
plus one bound, assuming the §24 partition bound for diameter-preserving
orthogonal projections of the same model. -/
theorem affine_partition (h : ProjectorModel p) (b : G) (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (hproj : ∀ W : Submodule ℝ E,
      diam (W.starProjection '' (p '' sphere (0 : V) 1)) = diam (p '' sphere (0 : V) 1) →
      StrictPartition (W.starProjection '' (p '' sphere (0 : V) 1)) (Module.finrank ℝ W + 1)) :
    StrictPartition ((fun z => T z + b) '' (p '' sphere (0 : V) 1))
      (Module.finrank ℝ G + 1) := by
  refine affine_projector_partition b h.compact h.diam_sq ?_ hD hd ?_ ?_ hproj
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((h.norm_sq (by simpa using hz)).trans (h.norm_sq (by simpa using hw)).symm)
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ _
    exact h.parallel (by simpa using hz) (by simpa using hw)
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    exact h.diameter_scalar (by simpa using hz) (by simpa using hw) hD hd he

omit [FiniteDimensional ℝ G] in
/-- The rank bound is unchanged if the affine image lies in a larger ambient space. -/
theorem affine_partition_rank (h : ProjectorModel p) (b : G) (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (hproj : ∀ W : Submodule ℝ E,
      diam (W.starProjection '' (p '' sphere (0 : V) 1)) = diam (p '' sphere (0 : V) 1) →
      StrictPartition (W.starProjection '' (p '' sphere (0 : V) 1)) (Module.finrank ℝ W + 1)) :
    StrictPartition ((fun z => T z + b) '' (p '' sphere (0 : V) 1))
      (Module.finrank ℝ (LinearMap.range T) + 1) := by
  let C := p '' sphere (0 : V) 1
  let R := T.rangeRestrict
  have hR : diam (R '' C) = D := by
    have hi : Isometry (Subtype.val : LinearMap.range T → G) := isometry_subtype_coe
    rw [← hi.diam_image, Set.image_image]
    exact hd
  have hr : StrictPartition (R '' C) (Module.finrank ℝ (LinearMap.range T) + 1) := by
    simpa only [add_zero] using h.affine_partition (0 : LinearMap.range T) hD hR hproj
  have hc : IsCompact C := h.compact
  have hcont := R.continuous_of_finiteDimensional
  have hcov := (strictMultiCover_one_iff (hc.image hcont).isBounded).mpr hr
  have hg : Continuous (fun z => T z + b) := T.continuous_of_finiteDimensional.add continuous_const
  have he : diam ((fun z => T z + b) '' C) = D := by
    have hi : Isometry (fun z : G => z + b) := Isometry.of_dist_eq fun z w => dist_add_right _ _ _
    simpa only [Set.image_image] using (hi.diam_image (T '' C)).trans hd
  rw [← strictMultiCover_one_iff (hc.image hg).isBounded]
  apply hcov.transfer hc hcont hg (hD.trans_eq he.symm)
  intro z _ w _ hzw
  rw [dist_add_right] at hzw
  exact hzw.trans (he.trans hR.symm)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
/-- Every orthonormal triple resolves the identity. -/
theorem sum_zero (h : ProjectorModel p) (e : OrthonormalBasis (Fin 3) ℂ V) :
    ∑ i, p (e i) = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [sum_inner]
  simp_rw [h.gram _ (e.orthonormal.1 _) _ (e.orthonormal.1 _)]
  rw [Finset.sum_sub_distrib, e.sum_sq_norm_inner_right, e.orthonormal.1 j]
  norm_num

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] in
/-- The affine dimension of the image equals the rank of its linear part. -/
theorem vectorSpan_image (h : ProjectorModel p) (T : E →ₗ[ℝ] G) (b : G) :
    vectorSpan ℝ ((fun z => T z + b) '' (p '' sphere (0 : V) 1)) = LinearMap.range T := by
  let C := p '' sphere (0 : V) 1
  let X := (fun z => T z + b) '' C
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨x, _, rfl⟩, _, ⟨y, _, rfl⟩, rfl⟩
    exact ⟨x-y, by simp⟩
  rw [← Submodule.map_top, ← h.full, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨z,hz,rfl⟩
  let e := (stdOrthonormalBasis ℂ V).reindex (finCongr h.dim)
  have hd (i : Fin 3) : T z - T (p (e i)) ∈ vectorSpan ℝ X := by
    have hm : T z + b ∈ X := ⟨z,hz,rfl⟩
    have hn : T (p (e i)) + b ∈ X := ⟨_,⟨_,by simp,rfl⟩,rfl⟩
    simpa using vsub_mem_vectorSpan ℝ hm hn
  have hs : ∑ i, (T z - T (p (e i))) ∈ vectorSpan ℝ X :=
    (vectorSpan ℝ X).sum_mem fun i _ => hd i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, ← map_sum, h.sum_zero e, map_zero, sub_zero] at hs
  have hm := (vectorSpan ℝ X).smul_mem (1/3 : ℝ) hs
  rw [smul_smul] at hm
  norm_num at hm
  exact hm

omit [FiniteDimensional ℝ G] in
/-- The dimension-plus-one conclusion of §25 with intrinsic affine dimension. -/
theorem affine_partition_dim (h : ProjectorModel p) (b : G) (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (hproj : ∀ W : Submodule ℝ E,
      diam (W.starProjection '' (p '' sphere (0 : V) 1)) = diam (p '' sphere (0 : V) 1) →
      StrictPartition (W.starProjection '' (p '' sphere (0 : V) 1)) (Module.finrank ℝ W + 1)) :
    StrictPartition ((fun z => T z + b) '' (p '' sphere (0 : V) 1))
      (Module.finrank ℝ (vectorSpan ℝ ((fun z => T z + b) '' (p '' sphere (0 : V) 1))) + 1) := by
  rw [h.vectorSpan_image]
  exact h.affine_partition_rank b hD hd hproj

/-- The projection bound from §24 for a given source. -/
def ProjectionBound (C : Set E) : Prop :=
  ∀ W : Submodule ℝ E, diam (W.starProjection '' C) = diam C →
    StrictPartition (W.starProjection '' C) (Module.finrank ℝ W + 1)

/-- The dimension-plus-one bound for every positive-dimensional affine image. -/
def AffineBound (C : Set E) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Prop :=
  ∀ (L : E →ₗ[ℝ] F) (b : F), 0 < Module.finrank ℝ (vectorSpan ℝ ((fun z => L z + b) '' C)) →
    StrictPartition ((fun z => L z + b) '' C)
      (Module.finrank ℝ (vectorSpan ℝ ((fun z => L z + b) '' C)) + 1)

omit [FiniteDimensional ℝ G] in
theorem affine_bound (h : ProjectorModel p)
    (hproj : ProjectionBound (p '' sphere (0 : V) 1)) : AffineBound (p '' sphere (0 : V) 1) G := by
  intro L b hd
  let C := p '' sphere (0 : V) 1
  have hsp : vectorSpan ℝ (L '' C) = LinearMap.range L := by
    simpa only [add_zero, C] using h.vectorSpan_image L (0 : G)
  have hn : (L '' C).Nontrivial := by
    by_contra he
    have hz := (vectorSpan_eq_bot_iff_subsingleton ℝ).mpr (Set.not_nontrivial_iff.mp he)
    rw [hsp] at hz
    rw [h.vectorSpan_image, hz] at hd
    simp at hd
  have hC : IsCompact C := h.compact
  have hD := Metric.diam_pos hn (hC.image L.continuous_of_finiteDimensional).isBounded
  exact h.affine_partition_dim (T := L) b hD rfl hproj

omit [FiniteDimensional ℝ E] in
private theorem normalize_triple {z x y : E} {c d e : ℝ}
    (he : u = c • z + d • x + e • y) (ht : c + d + e = 0)
    (hc : c ≠ 0) (ha : -d/c ∈ Set.Icc (0:ℝ) 1) :
    ∃ r a : ℝ, r ≠ 0 ∧ a ∈ Set.Icc (0:ℝ) 1 ∧
      r • u = z - (a • x + (1-a) • y) := by
  refine ⟨c⁻¹,-d/c,inv_ne_zero hc,ha,?_⟩
  have hx : -(-d/c) = c⁻¹ * d := by rw [div_eq_inv_mul]; ring
  have hy : -(1 - -d/c) = c⁻¹ * e := by
    rw [show e = -(c+d) by linarith,div_eq_inv_mul,mul_neg,mul_neg,mul_add,inv_mul_cancel₀ hc]
    ring
  rw [he,smul_add,smul_add,smul_smul,smul_smul,smul_smul,inv_mul_cancel₀ hc,one_smul,
    sub_eq_add_neg,neg_add,← neg_smul,← neg_smul,hx,hy,add_assoc]

omit [FiniteDimensional ℝ E] in
/-- Every nonzero direction points, up to sign and scale, from a convex
combination of two orthogonal projectors to their common orthogonal line.
Either sign is possible when the middle eigenvalue is zero. -/
theorem spectral_triple (h : ProjectorModel p) (hu : u ≠ 0) :
    ∃ z x y : V, ‖z‖ = 1 ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      ⟪z,x⟫_ℂ = 0 ∧ ⟪z,y⟫_ℂ = 0 ∧ ⟪x,y⟫_ℂ = 0 ∧
      ∃ r a : ℝ, r ≠ 0 ∧ a ∈ Set.Icc (0:ℝ) 1 ∧
        r • u = p z - (a • p x + (1-a) • p y) := by
  obtain ⟨A,hA⟩ := h.exists_rep u
  let b := hA.symm.eigenvectorBasis h.dim
  let μ := hA.symm.eigenvalues h.dim
  have ht : μ 0 + μ 1 + μ 2 = 0 := by
    rw [← Fin.sum_univ_three, ← hA.symm.re_trace_eq_sum_eigenvalues h.dim, hA.trace, map_zero]
  have hn (i) : ‖b i‖ = 1 := b.orthonormal.1 i
  have h01 : ⟪b 0,b 1⟫_ℂ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have h02 : ⟪b 0,b 2⟫_ℂ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have h12 : ⟪b 1,b 2⟫_ℂ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have he : u = μ 0 • p (b 0) + μ 1 • p (b 1) + μ 2 • p (b 2) := by
    have hi (i : Fin 3) : A (b i) = (μ i : ℂ) • b i := hA.symm.apply_eigenvectorBasis h.dim i
    have hr (i) := (h.rep_Q (hn i)).smul (μ i)
    have hs := hA.sub (((hr 0).add (hr 1)).add (hr 2))
    refine sub_eq_zero.mp (hs.eq_zero h ?_)
    apply zero_of_vanish h.dim hs.symm hs.trace (hn 0) (hn 1) h01
    all_goals
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply,Q_apply,hi,
        inner_self_eq_one_of_norm_eq_one (hn _),h01,inner_eq_zero_symm.mp h01,
        inner_eq_zero_symm.mp h02,inner_eq_zero_symm.mp h12,
        zero_smul,zero_sub,← neg_smul,← sub_smul,← add_smul,← mul_smul]
      rw [show μ 2 = -(μ 0 + μ 1) by linarith,Complex.ofReal_neg,Complex.ofReal_add]
    · convert zero_smul ℂ (b 0) using 2
      ring
    · convert zero_smul ℂ (b 1) using 2
      ring
  have h10 : μ 1 ≤ μ 0 := hA.symm.eigenvalues_antitone h.dim (by decide)
  have h21 : μ 2 ≤ μ 1 := hA.symm.eigenvalues_antitone h.dim (by decide)
  have h20 : μ 2 < μ 0 := by
    by_contra! hh
    have h0 : μ 0 = 0 := by linarith
    have h1 : μ 1 = 0 := by linarith
    have h2 : μ 2 = 0 := by linarith
    exact hu (by simpa only [h0,h1,h2,zero_smul,add_zero] using he)
  have hp : 0 < μ 0 := by linarith
  have hm : μ 2 < 0 := by linarith
  rcases le_total (μ 1) 0 with hs | hs
  · refine ⟨b 0,b 1,b 2,hn 0,hn 1,hn 2,h01,h02,h12,normalize_triple he ht hp.ne' ?_⟩
    exact ⟨div_nonneg (neg_nonneg.mpr hs) hp.le,(div_le_one hp).mpr (by linarith)⟩
  · have he' : u = μ 2 • p (b 2) + μ 1 • p (b 1) + μ 0 • p (b 0) := by
      rw [he,add_comm,add_assoc,add_comm (μ 0 • _)]
    refine ⟨b 2,b 1,b 0,hn 2,hn 1,hn 0,inner_eq_zero_symm.mp h12,inner_eq_zero_symm.mp h02,
      inner_eq_zero_symm.mp h01,normalize_triple he' (by linarith) hm.ne ?_⟩
    exact ⟨div_nonneg_of_nonpos (neg_nonpos.mpr hs) hm.le,(div_le_one_of_neg hm).mpr (by linarith)⟩

/-! ## The coordinate model

The columns are the actual columns of the centered Hermitian projector.
We work in their real span with the Euclidean norm on the nine complex entries. -/

namespace Columns

abbrev Vector := EuclideanSpace ℂ (Fin 3)
abbrev MatrixSpace := PiLp 2 (fun _ : Fin 3 => Vector)

/-- The columns of x x* − I/3. -/
noncomputable def matrix (x : Vector) : MatrixSpace :=
  WithLp.toLp 2 (fun i => Q x (EuclideanSpace.basisFun (Fin 3) ℂ i))

theorem gram_complex {x y : Vector} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪matrix x, matrix y⟫_ℂ = ((‖⟪x,y⟫_ℂ‖^2 - 1/3 : ℝ) : ℂ) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  obtain ⟨hs,ht,he⟩ := Q_props finrank_euclideanSpace_fin hx
  have hcomp : (Q x).comp (Q y) =
      (rankOne ℂ (Q x y) y).toLinearMap - (1/3 : ℂ) • Q x := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply, Q_apply y, map_sub, map_smul, map_smul]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      rankOne_apply]
  calc
    ⟪matrix x, matrix y⟫_ℂ = ∑ i, ⟪Q x (b i), Q y (b i)⟫_ℂ := rfl
    _ = ∑ i, ⟪b i, (Q x).comp (Q y) (b i)⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro i _
      exact hs _ _
    _ = _ := by
      rw [← LinearMap.trace_eq_sum_inner, hcomp, map_sub, map_smul, trace_rankOne, ht,
        smul_zero, sub_zero, ← hs, he y hy]

theorem gram {x y : Vector} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪matrix x, matrix y⟫_ℝ = ‖⟪x,y⟫_ℂ‖^2 - 1/3 := by
  have hr := congrArg Complex.re (gram_complex hx hy)
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Complex.add_re, Complex.ofReal_re] at hr ⊢
  exact hr

/-- The real linear span of the centered Hermitian projectors. -/
noncomputable def space : Submodule ℝ MatrixSpace :=
  Submodule.span ℝ (matrix '' sphere (0 : Vector) 1)

/-- Centered rank-one projectors, extended by zero off the unit sphere. -/
noncomputable def centered (x : Vector) : space := by
  classical
  exact if hx : ‖x‖ = 1 then
    ⟨matrix x, Submodule.subset_span ⟨x, by simpa using hx, rfl⟩⟩ else 0

theorem centered_apply {x : Vector} (hx : ‖x‖ = 1) : (centered x).val = matrix x := by
  simp [centered, hx]

theorem model : ProjectorModel centered := by
  refine ⟨finrank_euclideanSpace_fin, ?_, ?_⟩
  · intro x hx y hy
    change ⟪(centered x).val,(centered y).val⟫_ℝ = _
    rw [centered_apply hx, centered_apply hy, gram hx hy]
  · apply Submodule.map_injective_of_injective space.injective_subtype
    rw [Submodule.map_subtype_top, Submodule.map_span, Set.image_image]
    have he : (fun x => space.subtype (centered x)) '' sphere (0 : Vector) 1 =
        matrix '' sphere (0 : Vector) 1 := by
      apply Set.image_congr
      intro x hx
      exact centered_apply (by simpa using hx)
    rw [he]
    rfl

/-- The canonical centered complex projective plane. -/
noncomputable def source : Set space := centered '' sphere (0 : Vector) 1

omit [FiniteDimensional ℝ G] in
/-- Affine images of the centered complex projective plane in their intrinsic
affine dimension. The only geometric input left is the §24 projection bound. -/
theorem affine_partition (hproj : ProjectionBound source) : AffineBound source G :=
  model.affine_bound hproj

end Columns

end ProjectorModel

end BorsukParity
