module

public import BorsukParity.ProjectorGeometry
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-! Projector diameters in §24. On any subspace of dimension at least two
one can balance the two extreme support values by the intermediate value
theorem. For the centered complex projective plane, the scalar identity of
§25 identifies such a direction with the direction of a diameter chord. -/

open Set Metric InnerProductSpace BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity.ProjectorModel

variable {V E G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] {p : V → E}

/-- The origin bisects the supporting slab in direction u. -/
def BalancedScore (C : Set E) (u : E) : Prop :=
  ∃ x ∈ C, ∃ y ∈ C, ⟪u,x⟫_ℝ + ⟪u,y⟫_ℝ = 0 ∧
    ∀ z ∈ C, ⟪u,y⟫_ℝ ≤ ⟪u,z⟫_ℝ ∧ ⟪u,z⟫_ℝ ≤ ⟪u,x⟫_ℝ

/-- The signed imbalance is continuous and odd. -/
theorem odd_support {C : Set E} (hc : IsCompact C) (hne : C.Nonempty)
    (hb : ∀ x ∈ C, ‖x‖ ≤ 1) :
    ∃ F : E → ℝ, Continuous F ∧ (∀ u, F (-u) = -F u) ∧
      ∀ u, F u = 0 → BalancedScore C u := by
  choose m hm hmax using fun u : E =>
    hc.exists_isMaxOn hne (f := fun x => ⟪(u:E),x⟫_ℝ)
      (continuous_const.inner continuous_id).continuousOn
  let f (u : E) := ⟪(u:E),m u⟫_ℝ
  have hle (u v : E) : f u - f v ≤ dist u v := by
    have h := (real_inner_le_norm ((u:E) - v) (m u)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hb _ (hm _)))
    rw [inner_sub_left] at h
    have h' : ⟪(v:E),m u⟫_ℝ ≤ f v := hmax v (hm _)
    rw [dist_eq_norm]
    unfold f at *
    linarith only [h,h']
  have hf : Continuous f := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq, abs_le]
    simp only [NNReal.coe_one, one_mul]
    exact ⟨by linarith [hle v u, dist_comm v u], hle u v⟩
  refine ⟨fun u => f u - f (-u), hf.sub (hf.comp continuous_neg),
    fun u => by simp, ?_⟩
  intro u he
  refine ⟨m u, hm _, m (-u), hm _, ?_, fun z hz => ⟨?_, hmax u hz⟩⟩
  · simpa [f, sub_neg_eq_add] using he
  · have h : ⟪-u,z⟫_ℝ ≤ ⟪-u,m (-u)⟫_ℝ := hmax (-u) hz
    simpa using h

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The support imbalance for the centered projective plane. -/
theorem imbalance (h : ProjectorModel p) :
    ∃ F : E → ℝ, Continuous F ∧ (∀ u, F (-u) = -F u) ∧
      ∀ u, F u = 0 → BalancedScore (p '' sphere (0 : V) 1) u := by
  refine odd_support h.compact ?_ ?_
  · by_contra! he
    have hd := h.diam_sq
    simp [he] at hd
  · rintro _ ⟨x,hx,rfl⟩
    nlinarith [h.norm_sq (show ‖x‖ = 1 by simpa using hx)]

/-- In a balanced direction the two extreme projectors form a diameter pair,
and their difference is parallel to the direction. -/
theorem balanced_chord (h : ProjectorModel p) {u : E} (hun : u ≠ 0)
    (hb : BalancedScore (p '' sphere (0 : V) 1) u) :
    ∃ x ∈ p '' sphere (0 : V) 1, ∃ y ∈ p '' sphere (0 : V) 1,
      dist x y = diam (p '' sphere (0 : V) 1) ∧ ∃ a : ℝ, u = a • (x-y) := by
  let C := p '' sphere (0 : V) 1
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hsum, hbounds⟩ := hb
  let T := innerₗ E u
  let D := T (p x) - T (p y)
  have hbx : p x ∈ C := ⟨x,hx,rfl⟩
  have hby : p y ∈ C := ⟨y,hy,rfl⟩
  have hD : 0 < D := by
    have hz : ∀ z ∈ C, T (p y) ≤ T z ∧ T z ≤ T (p x) := hbounds
    by_contra! hn
    have he : (T '' C).Subsingleton := by
      rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
      unfold D at hn
      linarith [(hz v hv).1, (hz v hv).2, (hz w hw).1, (hz w hw).2]
    have hsp : vectorSpan ℝ (T '' C) = LinearMap.range T := by
      simpa only [add_zero] using h.vectorSpan_image T 0
    have ht : T = 0 := LinearMap.range_eq_bot.mp
      (hsp.symm.trans ((vectorSpan_eq_bot_iff_subsingleton ℝ).mpr he))
    have hh : ⟪u,u⟫_ℝ = 0 := DFunLike.congr_fun ht u
    exact hun ((inner_self_eq_zero (𝕜 := ℝ)).mp hh)
  have hdist : dist (T (p x)) (T (p y)) = D := (Real.dist_eq _ _).trans (abs_of_pos hD)
  have hdiam : diam (T '' C) = D := by
    refine le_antisymm (diam_le_of_forall_dist_le hD.le ?_)
      (hdist.symm.trans_le (dist_le_diam_of_mem
        (h.compact.image T.continuous_of_finiteDimensional).isBounded
        (mem_image_of_mem T hbx) (mem_image_of_mem T hby)))
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    rw [Real.dist_eq,abs_le]
    have hl : T (p y) ≤ T z ∧ T z ≤ T (p x) := hbounds z hz
    have hr : T (p y) ≤ T w ∧ T w ≤ T (p x) := hbounds w hw
    unfold D
    constructor <;> linarith
  have hnx : ‖x‖ = 1 := by simpa using hx
  have hny : ‖y‖ = 1 := by simpa using hy
  obtain ⟨t, ht⟩ := h.diameter_scalar hnx hny hD hdiam hdist
  have hT : T (p x-p y) = D := map_sub _ _ _
  have hadj : LinearMap.adjoint T D = D • u := by
    apply ext_inner_right ℝ
    intro z
    rw [LinearMap.adjoint_inner_left, real_inner_smul_left, Real.inner_apply]
    rfl
  change (D^2/2) • (p x-p y) - LinearMap.adjoint T (T (p x-p y)) = _ at ht
  rw [hT, hadj] at ht
  have hzero : ⟪p x-p y,p x+p y⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm (p x) (p y),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h.norm_sq hnx, h.norm_sq hny]
    ring
  have he : t = 0 := by
    have hpos : 0 < ‖p x+p y‖^2 := by
      rw [norm_add_sq_real, h.norm_sq hnx, h.norm_sq hny, h.gram x hnx y hny]
      nlinarith [sq_nonneg ‖⟪x,y⟫_ℂ‖]
    have hh := congrArg (fun z => ⟪z,p x+p y⟫_ℝ) ht
    simp only [inner_sub_left, real_inner_smul_left, hzero, mul_zero, inner_add_right u, hsum,
      sub_zero, real_inner_self_eq_norm_sq] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right hpos.ne'
  rw [he, zero_smul, sub_eq_zero] at ht
  refine ⟨p x,hbx,p y,hby,?_,D/2,?_⟩
  · have hh := congrArg (fun z => ⟪z,p x-p y⟫_ℝ) ht
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq] at hh
    change _ = D * T (p x-p y) at hh
    rw [hT] at hh
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) diam_nonneg, h.diam_sq]
    exact mul_left_cancel₀ (show D^2/2 ≠ 0 by positivity) (by linarith only [hh])
  · apply (smul_right_injective E hD.ne')
    change D • u = D • ((D/2) • (p x-p y))
    rw [smul_smul, ← ht, show D*(D/2) = D^2/2 by ring]

/-- Every subspace of dimension at least two contains a full diameter difference. -/
theorem diameter_in_subspace (h : ProjectorModel p) (W : Submodule ℝ E)
    (hw : 2 ≤ Module.finrank ℝ W) :
    ∃ x ∈ p '' sphere (0 : V) 1, ∃ y ∈ p '' sphere (0 : V) 1,
      dist x y = diam (p '' sphere (0 : V) 1) ∧ x-y ∈ W := by
  obtain ⟨F, hf, hodd, hb⟩ := h.imbalance
  have hr : 1 < Module.rank ℝ W := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hw
  have hs := isConnected_sphere hr (0 : W) (show (0:ℝ) ≤ 1 by norm_num)
  obtain ⟨w, hw⟩ := hs.nonempty
  have hn : -w ∈ sphere (0 : W) 1 := by simpa using hw
  have hc : Continuous (fun u : W => F (u:E)) := hf.comp continuous_subtype_val
  have he : ∃ u ∈ sphere (0 : W) 1, F (u:E) = 0 := by
    rcases le_total (F (w:E)) 0 with hw' | hw'
    · exact hs.isPreconnected.intermediate_value₂ hw hn hc.continuousOn
        continuousOn_const hw' (by simpa [hodd] using hw')
    · exact hs.isPreconnected.intermediate_value₂ hn hw hc.continuousOn
        continuousOn_const (by simpa [hodd] using hw') hw'
  obtain ⟨u, hu, he⟩ := he
  have hnu : ‖(u:E)‖ = 1 := by simpa using hu
  have hun : (u:E) ≠ 0 := norm_ne_zero_iff.mp (hnu ▸ one_ne_zero)
  obtain ⟨x, hx, y, hy, hd, a, ha⟩ := h.balanced_chord hun (hb _ he)
  have hna : a ≠ 0 := fun hn => hun (by rw [ha, hn, zero_smul])
  exact ⟨x,hx,y,hy,hd,(W.smul_mem_iff hna).mp (ha ▸ u.property)⟩

/-- Every orthogonal projection of the complex projective plane in
dimension at least two has squared diameter two. -/
theorem projection_diam (h : ProjectorModel p) {W : Submodule ℝ E}
    (hw : 2 ≤ Module.finrank ℝ W) :
    diam (W.starProjection '' (p '' sphere (0 : V) 1)) = diam (p '' sphere (0 : V) 1) := by
  refine le_antisymm (diam_le_of_forall_dist_le diam_nonneg ?_) ?_
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [dist_eq_norm, ← map_sub]
    exact (W.norm_starProjection_apply_le _).trans
      ((dist_eq_norm x y).symm.trans_le (dist_le_diam_of_mem h.compact.isBounded hx hy))
  · obtain ⟨x,hx,y,hy,hd,hm⟩ := h.diameter_in_subspace W hw
    have hle := dist_le_diam_of_mem (h.compact.image W.starProjection.continuous).isBounded
      (mem_image_of_mem W.starProjection hx) (mem_image_of_mem W.starProjection hy)
    rwa [dist_eq_norm, ← map_sub, W.norm_starProjection_apply hm, ← dist_eq_norm, hd] at hle

theorem projection_diam_sq (h : ProjectorModel p) {W : Submodule ℝ E}
    (hw : 2 ≤ Module.finrank ℝ W) :
    diam (W.starProjection '' (p '' sphere (0 : V) 1)) ^ 2 = 2 := by
  rw [h.projection_diam hw, h.diam_sq]

/-- The diameter pairs are precisely the orthogonal pairs whose
difference belongs to the retained subspace. -/
theorem projection_pair_iff (h : ProjectorModel p) {W : Submodule ℝ E}
    (hw : 2 ≤ Module.finrank ℝ W) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dist (W.starProjection (p x)) (W.starProjection (p y)) =
      diam (W.starProjection '' (p '' sphere (0 : V) 1)) ↔
      ⟪x, y⟫_ℂ = 0 ∧ p x - p y ∈ W := by
  have hd : dist (p x) (p y) = diam (p '' sphere (0 : V) 1) ↔ ⟪x,y⟫_ℂ = 0 := by
    rw [← sq_eq_sq₀ dist_nonneg diam_nonneg, h.dist_sq hx hy, h.diam_sq]
    constructor
    · intro he
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : ‖⟪x,y⟫_ℂ‖^2 = 0))
    · intro he
      norm_num [he]
  rw [h.projection_diam hw, ← hd, dist_eq_norm, ← map_sub, dist_eq_norm,
    W.mem_iff_norm_starProjection]
  constructor
  · intro he
    have hle := dist_le_diam_of_mem h.compact.isBounded
      (show p x ∈ p '' sphere (0 : V) 1 from ⟨x, by simpa using hx, rfl⟩)
      (show p y ∈ p '' sphere (0 : V) 1 from ⟨y, by simpa using hy, rfl⟩)
    rw [dist_eq_norm] at hle
    have hh := le_antisymm hle (he.symm.trans_le (W.norm_starProjection_apply_le _))
    exact ⟨hh,he.trans hh.symm⟩
  · exact fun h => h.2.trans h.1

/-- A diameter endpoint has a unique lift as a projector, regardless
of the phase choice of the representing unit vector. -/
theorem unique_lift (h : ProjectorModel p) {W : Submodule ℝ E}
    (hw : 2 ≤ Module.finrank ℝ W) {x y z : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hd : dist (W.starProjection (p x)) (W.starProjection (p y)) =
      diam (W.starProjection '' (p '' sphere (0 : V) 1)))
    (he : W.starProjection (p x) = W.starProjection (p z)) : p x = p z := by
  have hd' := hd
  rw [he] at hd'
  have h1 := ((h.projection_pair_iff hw hx hy).mp hd).2
  have h2 := ((h.projection_pair_iff hw hz hy).mp hd').2
  have hm := W.sub_mem h1 h2
  rw [sub_sub_sub_cancel_right] at hm
  have hh := Submodule.starProjection_eq_self_iff.mpr hm
  rw [map_sub, he, sub_self] at hh
  exact sub_eq_zero.mp hh.symm

variable [CompleteSpace G] {T : E →L[ℝ] G}

/-- The contraction corollary, including its multicover version. -/
theorem contraction (h : ProjectorModel p) (hT : ‖T‖ ≤ 1)
    (hk : 2 ≤ Module.finrank ℝ (equalitySpace T)) :
    diam (T '' (p '' sphere (0 : V) 1)) ^ 2 = 2 ∧
    ∀ s n, StrictMultiCover (T '' (p '' sphere (0 : V) 1)) s n ↔
      StrictMultiCover ((equalitySpace T).starProjection '' (p '' sphere (0 : V) 1)) s n := by
  have hp : 0 < diam (p '' sphere (0 : V) 1) := by
    nlinarith [h.diam_sq, diam_nonneg (s := p '' sphere (0 : V) 1)]
  have hd := h.projection_diam hk
  exact ⟨by rw [contraction_diam hT h.compact hp hd, h.diam_sq],
    fun _ _ => strictMultiCover_contraction_iff hT h.compact hp hd⟩

end BorsukParity.ProjectorModel
