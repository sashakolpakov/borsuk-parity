module

public import BorsukParity.ProjectorCharts

@[expose] public section

/-! Balanced projection images fill the sphere at half the diameter.
Taking scalar multiples covers the whole retained space. The four
chart parameters and one radial parameter bound its dimension by five,
which suffices for the six-piece strict-loss theorem. -/

open Set Metric InnerProductSpace BorsukFormal
open scoped InnerProductSpace NNReal ENNReal

namespace BorsukParity.ProjectorModel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {p : V → E} {W : Submodule ℝ E}

/-- The full diameter chord in a balanced direction projects to an
antipodal pair with the same difference. -/
theorem balanced_pair (h : ProjectorModel p)
    (hb : ∀ u ∈ W, BalancedScore (p '' sphere (0 : V) 1) u)
    (u : W) (hn : (u:E) ≠ 0) :
    ∃ x ∈ p '' sphere (0 : V) 1, ∃ y ∈ p '' sphere (0 : V) 1,
      W.starProjection y = -W.starProjection x ∧
      ‖W.starProjection x‖ = diam (p '' sphere (0 : V) 1) / 2 ∧
      ∃ b : ℝ, b • W.starProjection x = (u:E) := by
  obtain ⟨x,hx,y,hy,hd,a,ha⟩ := h.balanced_chord hn (hb _ u.property)
  have hna : a ≠ 0 := fun he => hn (by rw [ha, he, zero_smul])
  have hm := (W.smul_mem_iff hna).mp (show a • (x-y) ∈ W by rw [← ha]; exact u.property)
  have he : W.starProjection x - W.starProjection y = x-y := by
    rw [← map_sub, Submodule.starProjection_eq_self_iff.mpr hm]
  have hn' : W.starProjection x + W.starProjection y = 0 := by
    have hdx := pow_le_pow_left₀ (norm_nonneg _) (balanced_radius h.compact hb hx) 2
    have hdy := pow_le_pow_left₀ (norm_nonneg _) (balanced_radius h.compact hb hy) 2
    have hsub := congrArg (fun z => ‖z‖^2) he
    change ‖W.starProjection x - W.starProjection y‖^2 = ‖x-y‖^2 at hsub
    rw [← dist_eq_norm x y, hd, norm_sub_sq_real] at hsub
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_add_sq_real]
    linarith
  have hsum : (2 : ℝ) • W.starProjection x = x-y := by
    rw [← he, two_smul, eq_neg_of_add_eq_zero_right hn', sub_neg_eq_add]
  refine ⟨x,hx,y,hy,eq_neg_of_add_eq_zero_right hn',?_,a*2,?_⟩
  · have hh := congrArg norm hsum
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), ← dist_eq_norm, hd] at hh
    linarith
  · rw [← smul_smul, hsum, ← ha]

/-- Every vector in the balanced subspace is a scalar multiple of a
projected point. For nonzero vectors the point has norm diam C / 2. -/
theorem balanced_rays (h : ProjectorModel p)
    (hb : ∀ u ∈ W, BalancedScore (p '' sphere (0 : V) 1) u) (u : W) :
    ∃ x ∈ p '' sphere (0 : V) 1, ∃ a : ℝ, a • W.orthogonalProjectionOnto x = u := by
  by_cases hn : (u : E) = 0
  · obtain ⟨x,hx,_⟩ := hb _ u.property
    exact ⟨x,hx,0,by rw [zero_smul]; exact Subtype.ext hn.symm⟩
  obtain ⟨x,hx,_,_,_,_,a,ha⟩ := h.balanced_pair hb u hn
  exact ⟨x,hx,a,Subtype.ext ha⟩

omit [FiniteDimensional ℝ E] in
private theorem ray_lip {K : ℝ≥0} {f : (Fin 4 → ℝ) → E} (hf : LipschitzWith K f)
    (hb : ∀ z, ‖f z‖ ≤ 1) (n : ℕ) :
    LipschitzOnWith (n*K + 1) (fun x : ℝ × (Fin 4 → ℝ) => x.1 • f x.2)
      {x | ‖x.1‖ ≤ (n:ℝ)} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y _
  have h1 : dist x.1 y.1 ≤ dist x y := le_max_left _ _
  have h2 : dist x.2 y.2 ≤ dist x y := le_max_right _ _
  have hle := (hf.dist_le_mul x.2 y.2).trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
  have ht : dist (x.1 • f y.2) (y.1 • f y.2) ≤ dist x y := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm]
    exact (mul_le_of_le_one_right dist_nonneg (hb _)).trans h1
  apply (dist_triangle _ (x.1 • f y.2) _).trans
  rw [dist_smul₀]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one]
  rw [add_mul, one_mul, mul_assoc]
  exact add_le_add (mul_le_mul hx hle dist_nonneg (by positivity)) ht

/-- A balanced subspace has dimension at most five. -/
theorem balanced_rank (h : ProjectorModel p)
    (hb : ∀ u ∈ W, BalancedScore (p '' sphere (0 : V) 1) u) :
    Module.finrank ℝ W ≤ 5 := by
  obtain ⟨f,L,hL,hm,hf⟩ := h.atlas
  let A := W.orthogonalProjectionOnto
  let g (i : Fin 3) := A ∘ f i
  have hg (i) : LipschitzWith (‖A‖₊ * L i) (g i) := A.lipschitzWith.comp (hL i)
  have hbound (i z) : ‖g i z‖ ≤ 1 := by
    apply (W.norm_orthogonalProjectionOnto_apply_le _).trans
    obtain ⟨x,hx,he⟩ := hm i z
    rw [← he]
    nlinarith [h.norm_sq (show ‖x‖ = 1 by simpa using hx)]
  let D (n : ℕ) := {x : ℝ × (Fin 4 → ℝ) | ‖x.1‖ ≤ (n:ℝ)}
  let F (i : Fin 3) (x : ℝ × (Fin 4 → ℝ)) := x.1 • g i x.2
  have hall : (univ : Set W) ⊆ ⋃ i, ⋃ n, F i '' D n := by
    intro u _
    obtain ⟨y,hy,a,ha⟩ := h.balanced_rays hb u
    obtain ⟨i,z,rfl⟩ := hf y hy
    obtain ⟨n,hn⟩ := exists_nat_ge ‖a‖
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨n, (a,z), hn, ha⟩⟩
  have hdim : dimH (univ : Set W) ≤ 5 := by
    apply (dimH_mono hall).trans
    rw [dimH_iUnion]
    apply iSup_le
    intro i
    rw [dimH_iUnion]
    apply iSup_le
    intro n
    apply (ray_lip (hg i) (hbound i) n).dimH_image_le.trans
    apply (dimH_mono (subset_univ _)).trans
    rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, Module.finrank_self]
    norm_num
  rw [Real.dimH_univ_eq_finrank] at hdim
  exact_mod_cast hdim

end BorsukParity.ProjectorModel
