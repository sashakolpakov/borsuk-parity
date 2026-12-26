module

public import BorsukParity.MixtureLabels
public import BorsukParity.ProjectorTriangle
public import BorsukParity.BlochMixture
public import BorsukParity.ColumnDimension

@[expose] public section

/-! Multiple covers of projections of the complex projective plane in
codimension at most two. We use a diameter triangle for the term 3s.
For the dimension term we represent a direction, up to scaling and
sign, as the difference of a point and a mixture on the opposite
complex line. Moving the mixture in the retained subspace gives a
second ray without changing the lost coordinates. -/

open Set Metric
open scoped InnerProductSpace

namespace BorsukParity.ProjectorModel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : V → E} {W : Submodule ℝ E} {s n : ℕ}

/-- All three projectors of some orthonormal basis lie in W. -/
theorem orthogonal_triple (h : ProjectorModel p) (hw : Module.finrank ℝ Wᗮ ≤ 2) :
    ∃ z x y : V, ‖z‖ = 1 ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      ⟪x,y⟫_ℂ = 0 ∧ ⟪z,x⟫_ℂ = 0 ∧ ⟪z,y⟫_ℂ = 0 ∧ p z ∈ W ∧ p x ∈ W ∧ p y ∈ W := by
  apply h.triple_of_pairs
  intro z hz
  obtain ⟨f,hf,hpair⟩ := h.bloch_pair hz
  obtain ⟨u,hu,he⟩ := two_constraints W hw f hf
  obtain ⟨x,y,hx,hy,hxy,hzx,hzy,h₁,h₂⟩ := hpair u hu
  exact ⟨x,y,hx,hy,hxy,hzx,hzy,by rwa [h₁,h₂] at he⟩

theorem triangle_lower (h : ProjectorModel p) (hw : Module.finrank ℝ Wᗮ ≤ 2)
    (hd : 2 ≤ Module.finrank ℝ W)
    (hcov : StrictMultiCover (W.starProjection '' (p '' sphere (0 : V) 1)) s n) :
    3*s ≤ n := by
  obtain ⟨z,x,y,hz,hx,hy,hxy,hzx,hzy,hz',hx',hy'⟩ := h.orthogonal_triple hw
  have hmem (v : V) (hv : ‖v‖ = 1) :
      W.starProjection (p v) ∈ W.starProjection '' (p '' sphere (0 : V) 1) :=
    mem_image_of_mem _ (mem_image_of_mem _ (by simpa using hv))
  exact three_mul_le (h.compact.image W.starProjection.continuous)
    (hmem z hz) (hmem x hx) (hmem y hy)
    ((h.projection_pair_iff hd hz hx).mpr ⟨hzx,W.sub_mem hz' hx'⟩)
    ((h.projection_pair_iff hd hz hy).mpr ⟨hzy,W.sub_mem hz' hy'⟩)
    ((h.projection_pair_iff hd hx hy).mpr ⟨hxy,W.sub_mem hx' hy'⟩) hcov

private theorem mixture_witness (h : ProjectorModel p) (hw : Module.finrank ℝ Wᗮ ≤ 2)
    (hd : 2 ≤ Module.finrank ℝ W) (u : W) (hu : ‖u‖ = 1) :
    ∃ r P Q, Mixture.Witness (p '' sphere (0 : V) 1) W u r P Q ∨
      Mixture.Witness (p '' sphere (0 : V) 1) W (-u) r P Q := by
  have hu' : ‖(u:E)‖ = 1 := hu
  obtain ⟨z,x,y,hz,hx,hy,hzx,hzy,hxy,r,a,_,ha,he⟩ :=
    h.spectral_triple (show (u:E) ≠ 0 by intro h0; simp [h0] at hu')
  let M := a • p x + (1-a) • p y
  obtain ⟨q,hq,hzq,hW,hchoice⟩ := h.bloch_mixture hw hz hx hy hzx hzy hxy ha
  have ha' := sub_nonneg.mpr ha.2
  have hm : ‖M‖^2 ≤ 2/3 := by
    have hle : ‖M‖ ≤ ‖p x‖ := by
      have heq : ‖p x‖ = ‖p y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        ((h.norm_sq hx).trans (h.norm_sq hy).symm)
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.1,Real.norm_of_nonneg ha',← heq]
      exact le_of_eq (by ring)
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (h.norm_sq hx)
  have hdif : p z - p q ∈ W := by
    have hw' : p z - M ∈ W := he ▸ W.smul_mem r u.property
    exact (sub_sub_sub_cancel_right (p z) (p q) M) ▸ W.sub_mem hw' hW
  have hface (v : W) (l : ℝ) (hl : 0 ≤ l) (hv : ‖v‖ = 1)
      (hf : l • (v:E) = p z - M) :
      Mixture.Witness (p '' sphere (0 : V) 1) W v l (p z) (p q) := by
    refine ⟨⟨⟨hl,?_⟩,mem_image_of_mem _ (by simpa using hz),
      mem_image_of_mem _ (by simpa using hq),?_,?_,?_,?_⟩,
      (h.projection_pair_iff hd hz hq).mpr ⟨hzq,hdif⟩⟩
    · have hn := norm_sub_le (p z) M
      rw [← hf,norm_smul,Real.norm_of_nonneg hl,show ‖(v:E)‖ = 1 from hv, mul_one] at hn
      have h₁ : ‖p z‖ ≤ 1 := by nlinarith [h.norm_sq hz]
      have h₂ : ‖M‖ ≤ 1 := by nlinarith
      linarith
    · rw [hf,inner_sub_left,real_inner_self_eq_norm_sq,h.norm_sq hz,real_inner_comm (p z) M]
      unfold M
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,h.gram _ hz _ hx,
        h.gram _ hz _ hy,hzx,hzy,norm_zero]
      ring
    · rwa [hf,sub_sub_cancel]
    · rw [hf,sub_sub_cancel]
      exact hchoice
    · rintro _ ⟨w,hw',rfl⟩
      have hw'' : ‖w‖ = 1 := by simpa using hw'
      rw [hf,sub_sub_cancel]
      unfold M
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
        h.gram _ hx _ hw'',h.gram _ hy _ hw'']
      linarith [mul_nonneg ha.1 (sq_nonneg ‖⟪x,w⟫_ℂ‖),mul_nonneg ha' (sq_nonneg ‖⟪y,w⟫_ℂ‖)]
  rcases le_total 0 r with hr | hr
  · exact ⟨r,_,_,Or.inl (hface u r hr hu he)⟩
  · exact ⟨-r,_,_,Or.inr (hface (-u) (-r) (neg_nonneg.mpr hr) (by simpa) (by simpa using he))⟩

/-- Both lower bounds of §26, in complex dimension three with at
most two lost coordinates. -/
theorem high_projection_lower (h : ProjectorModel p) (hw : Module.finrank ℝ Wᗮ ≤ 2)
    (hd : 2 ≤ Module.finrank ℝ W) (hs : 1 ≤ s)
    (hcov : StrictMultiCover (W.starProjection '' (p '' sphere (0 : V) 1)) s n) :
    max (3*s) (2*s + Module.finrank ℝ W - 1) ≤ n := by
  refine max_le (h.triangle_lower hw hd hcov) (Mixture.lower_of_witnesses h.compact
    ?_ ?_ hs (by omega) hcov (h.mixture_witness hw hd))
  · rintro _ ⟨x,hx,rfl⟩
    exact h.norm_sq (by simpa using hx)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [h.gram x (by simpa using hx) y (by simpa using hy)]
    linarith [sq_nonneg ‖⟪x,y⟫_ℂ‖]

/-- The sharp dimension term for a retained subspace of rank at
least six, and the three-ray bound for high multiplicities. -/
def HighRankBound (C : Set E) : Prop :=
  ∀ (W : Submodule ℝ E), 6 ≤ Module.finrank ℝ W → ∀ s n, 1 ≤ s →
    StrictMultiCover (W.starProjection '' C) s n →
    max (3*s) (2*s + Module.finrank ℝ W - 1) ≤ n

theorem high_rank_bound (h : ProjectorModel p) (he : Module.finrank ℝ E = 8) :
    HighRankBound (p '' sphere (0 : V) 1) := by
  intro W hd s n hs hc
  have hr := W.finrank_add_finrank_orthogonal
  rw [he] at hr
  exact h.high_projection_lower (by omega) (by omega) hs hc

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The same conclusion for any contraction preserving lengths on W. -/
def HighContractionBound (C : Set E) (G : Type*) [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] : Prop :=
  ∀ T : E →L[ℝ] G, ‖T‖ ≤ 1 → ∀ W : Submodule ℝ E, 6 ≤ Module.finrank ℝ W →
    (∀ x ∈ W, ‖T x‖ = ‖x‖) →
    diam (T '' C) = Real.sqrt 2 ∧
    ∀ s n, 1 ≤ s → StrictMultiCover (T '' C) s n →
      max (3*s) (2*s + Module.finrank ℝ W - 1) ≤ n

theorem high_contraction_bound (h : ProjectorModel p) (he : Module.finrank ℝ E = 8) :
    HighContractionBound (p '' sphere (0 : V) 1) G := by
  intro T hT W hd hi
  have hle : W ≤ equalitySpace T :=
    fun x hx => (mem_equalitySpace_iff hT x).mpr (hi x hx)
  have hdim := Submodule.finrank_mono hle
  have hh := h.contraction hT (by omega)
  constructor
  · rw [← hh.1, Real.sqrt_sq diam_nonneg]
  intro s n hs hc
  have hl := h.high_rank_bound he (equalitySpace T) (by omega) s n hs ((hh.2 s n).mp hc)
  omega

namespace Columns

/-- In ranks six, seven and eight, any s-fold cover needs at least
max(3s, 2s+d−1) labels. In particular, a partition needs d+1. -/
theorem high_rank_lower : HighRankBound source :=
  model.high_rank_bound column_dimension

theorem high_contraction_lower : HighContractionBound source G :=
  model.high_contraction_bound column_dimension

end Columns
end BorsukParity.ProjectorModel
