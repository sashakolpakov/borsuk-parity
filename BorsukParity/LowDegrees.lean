module

public import BorsukParity.DegreeExpansion
public import BorsukParity.SphereSymmetry
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

@[expose] public section

/-! The first two orthogonal layers of a vector field on a sphere.
The degree-zero component is the mean. The next component is the
restriction of a linear operator. Antipodal symmetry makes every such
restriction orthogonal to constants, and expansion in an orthonormal
basis writes it as a finite sum of degree-one generators. -/

open Set Metric MeasureTheory InnerProductSpace
open scoped InnerProductSpace ENNReal

namespace BorsukParity

open SphereLaw

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- Restriction of a linear map to the directions, as a linear family
in the Hilbert space of square-integrable fields. -/
private theorem linear_fields :
    ∃ J : (E →L[ℝ] G) →ₗ[ℝ] Lp G 2 (uniform (E := E)),
      ∀ L, J L =ᵐ[uniform] fun u : Directions E => L (u:E) := by
  let : CompactSpace (Directions E) := by
    apply isCompact_iff_compactSpace.mp
    change IsCompact ({u : E | ‖u‖ = 1} : Set E)
    rw [show {u : E | ‖u‖ = 1} = sphere (0 : E) 1 by ext u; simp]
    exact isCompact_sphere _ _
  let R : (E →L[ℝ] G) →ₗ[ℝ] C(Directions E,G) :=
    { toFun L := ⟨fun u => L (u:E), L.continuous.comp continuous_subtype_val⟩
      map_add' := fun _ _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => rfl }
  let T : C(Directions E,G) →L[ℝ] Lp G 2 uniform := ContinuousMap.toLp 2 uniform ℝ
  exact ⟨T.toLinearMap.comp R,fun L =>
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) uniform (R L)⟩

private theorem constant_pairing (b : G) (x : Lp G 2 (uniform (E := E))) :
    ⟪Lp.const 2 uniform b,x⟫_ℝ = ⟪b,∫ u, x u ∂uniform⟫_ℝ := by
  have hi : Integrable (fun u => x u) uniform := (Lp.memLp x).integrable (by norm_num)
  rw [L2.inner_def,← integral_inner hi b]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (μ := uniform (E := E)) (p := 2) b] with u hu
  exact congrArg (fun y => ⟪y,x u⟫_ℝ) hu

private theorem constant_mean (b : G) :
    (∫ u : Directions E, Lp.const 2 uniform b u ∂uniform) = b := by
  rw [integral_congr_ae (Lp.coeFn_const (μ := uniform (E := E)) (p := 2) b)]
  simp

/-- Every linear field is odd under the antipodal involution. -/
private theorem linear_mean (L : E →L[ℝ] G) :
    (∫ u : Directions E, L (u:E) ∂uniform) = 0 := by
  let R := LinearIsometryEquiv.neg (E := E) ℝ
  have hL : Continuous (fun u : Directions E => L (u:E)) :=
    L.continuous.comp continuous_subtype_val
  have hh := integral_map (μ := uniform) (rotate_meas R).aemeasurable
    hL.aestronglyMeasurable
  rw [uniform_rotate] at hh
  change (∫ u : Directions E, L (u:E) ∂uniform) = ∫ u : Directions E, L (-(u:E)) ∂uniform at hh
  simp only [map_neg,integral_neg] at hh
  have h2 : (2:ℝ) • (∫ u : Directions E, L (u:E) ∂uniform) = 0 := by
    rw [two_smul,eq_neg_iff_add_eq_zero.mp hh]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

variable (f : ℕ → E × G → Lp G 2 (uniform (E := E)))
  (hf : ∀ j i, f j i =ᵐ[uniform] fun u : Directions E => ⟪(u:E),i.1⟫_ℝ ^ j • i.2)

include hf

omit [FiniteDimensional ℝ G] in
private theorem degree_zero_generator (i : E × G) :
    f 0 i = Lp.const 2 uniform i.2 := by
  apply Lp.ext
  apply (hf 0 i).trans
  simp only [pow_zero,one_smul]
  exact (Lp.coeFn_const (μ := uniform (E := E)) (p := 2) i.2).symm

private theorem degree_zero_iff (y : Lp G 2 (uniform (E := E))) :
    y ∈ Degree.below f 1 ↔ ∃ b : G, Lp.const 2 uniform b = y := by
  let C : G →ₗ[ℝ] Lp G 2 (uniform (E := E)) := Lp.constₗ 2 uniform ℝ
  have hle : Degree.below f 1 ≤ LinearMap.range C := by
    apply Degree.below_le f (LinearMap.range C).closed_of_finiteDimensional
    intro j hj i
    have : j = 0 := by omega
    subst j
    exact ⟨i.2,(degree_zero_generator f hf i).symm⟩
  constructor
  · exact fun hy => hle hy
  rintro ⟨b,rfl⟩
  rw [← degree_zero_generator f hf (0,b)]
  exact Degree.gen f (by decide) _

omit [FiniteDimensional ℝ G] in
private theorem degree_one_generator
    (J : (E →L[ℝ] G) →ₗ[ℝ] Lp G 2 (uniform (E := E)))
    (hJ : ∀ L, J L =ᵐ[uniform] fun u : Directions E => L (u:E)) (i : E × G) :
    f 1 i = J (rankOne ℝ i.2 i.1) := by
  apply Lp.ext
  refine (hf 1 i).trans (Filter.EventuallyEq.trans ?_ (hJ _).symm)
  filter_upwards with u
  rw [pow_one,rankOne_apply,real_inner_comm]

private theorem linear_field_layer
    (J : (E →L[ℝ] G) →ₗ[ℝ] Lp G 2 (uniform (E := E)))
    (hJ : ∀ L, J L =ᵐ[uniform] fun u : Directions E => L (u:E)) (L : E →L[ℝ] G) :
    J L ∈ Degree.layer f 1 := by
  constructor
  · let e := stdOrthonormalBasis ℝ E
    have hL : ∑ i, rankOne ℝ (L (e i)) (e i) = L := by
      apply ContinuousLinearMap.ext
      intro u
      simp only [_root_.sum_apply,rankOne_apply]
      simpa only [map_sum,map_smul] using congrArg L (e.sum_repr' u)
    rw [← hL,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [← degree_one_generator f hf J hJ (e i,L (e i))]
    exact Degree.gen f (by decide) _
  · apply ((Degree.below f 1).mem_orthogonal _).mpr
    intro y hy
    obtain ⟨b,rfl⟩ := (degree_zero_iff f hf y).mp hy
    rw [constant_pairing,integral_congr_ae (hJ L),linear_mean,inner_zero_right]


/-- The affine fields form a closed subspace. Orthogonality to the
constants eliminates their translation term. -/
private theorem degree_one_all
    (J : (E →L[ℝ] G) →ₗ[ℝ] Lp G 2 (uniform (E := E)))
    (hJ : ∀ L, J L =ᵐ[uniform] fun u : Directions E => L (u:E))
    (y : Lp G 2 (uniform (E := E))) (hy : y ∈ Degree.layer f 1) :
    ∃ T : E →L[ℝ] G, J T = y := by
  let C : G →ₗ[ℝ] Lp G 2 (uniform (E := E)) := Lp.constₗ 2 uniform ℝ
  let W := LinearMap.range C ⊔ LinearMap.range J
  have hle : Degree.below f 2 ≤ W := by
    apply Degree.below_le f W.closed_of_finiteDimensional
    intro j hj i
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact (show LinearMap.range C ≤ W from le_sup_left) ⟨i.2,(degree_zero_generator f hf i).symm⟩
    · exact (show LinearMap.range J ≤ W from le_sup_right) ⟨_,(degree_one_generator f hf J hJ i).symm⟩
  have hw : y ∈ LinearMap.range C ⊔ LinearMap.range J := hle hy.1
  obtain ⟨u,⟨b,hb⟩,w,⟨T,hT⟩,hew⟩ := Submodule.mem_sup.mp hw
  have hc : u ∈ Degree.below f 1 := (degree_zero_iff f hf u).mpr ⟨b,hb⟩
  have hw' : w ∈ Degree.layer f 1 := hT ▸ linear_field_layer f hf J hJ T
  have hu : u ∈ (Degree.below f 1)ᗮ := by
    have hs := (Degree.below f 1)ᗮ.sub_mem hy.2 hw'.2
    rwa [← hew,add_sub_cancel_right] at hs
  have hz : u = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp
    (((Degree.below f 1).mem_orthogonal _).mp hu u hc)
  rw [hz,zero_add] at hew
  exact ⟨T,hT.trans hew⟩

/-- In the orthogonal expansion of a square-integrable sphere field, the
first two energies are the squared norm of its mean and the mean square
of the best linear approximation, respectively. -/
theorem low_degrees (x : Lp G 2 (uniform (E := E)))
    (v : ℕ → Lp G 2 (uniform (E := E)))
    (hv : ∀ j, v j ∈ Degree.layer f j)
    (hi : ∀ j y, y ∈ Degree.layer f j → ⟪y,v j⟫_ℝ = ⟪y,x⟫_ℝ) :
    ‖v 0‖^2 = ‖∫ u, x u ∂uniform‖^2 ∧
    ∃ T : E →L[ℝ] G, ‖v 1‖^2 = (∫ u : Directions E, ‖T (u:E)‖^2 ∂uniform) ∧
      ∀ L : E →L[ℝ] G, (∫ u : Directions E, ⟪L (u:E),T (u:E)⟫_ℝ ∂uniform) =
        (∫ u : Directions E, ⟪L (u:E),x u⟫_ℝ ∂uniform) := by
  constructor
  · obtain ⟨b,hb⟩ := (degree_zero_iff f hf (v 0)).mp (hv 0).1
    have h0 (a : G) : Lp.const 2 (uniform (E := E)) a ∈ Degree.layer f 0 := by
      rw [Degree.layer,Degree.below_zero,Submodule.bot_orthogonal_eq_top]
      exact ⟨(degree_zero_iff f hf _).mpr ⟨a,rfl⟩,Submodule.mem_top⟩
    have hmean : b = ∫ u, x u ∂uniform := by
      apply ext_inner_left ℝ
      intro a
      have h := hi 0 _ (h0 a)
      rw [← hb,constant_pairing,constant_pairing,constant_mean] at h
      exact h
    rw [← hb,← hmean,← real_inner_self_eq_norm_sq,constant_pairing,constant_mean,
      real_inner_self_eq_norm_sq]
  · obtain ⟨J,hJ⟩ := linear_fields (E := E) (G := G)
    obtain ⟨T,hT⟩ := degree_one_all f hf J hJ (v 1) (hv 1)
    refine ⟨T,?_,?_⟩
    · rw [← hT,← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hJ T] with u hu
      rw [hu,real_inner_self_eq_norm_sq]
    · intro L
      have he := hi 1 (J L) (linear_field_layer f hf J hJ L)
      rw [← hT,L2.inner_def,L2.inner_def] at he
      have h1 : (∫ u, ⟪J L u,J T u⟫_ℝ ∂uniform) =
          ∫ u : Directions E, ⟪L (u:E),T (u:E)⟫_ℝ ∂uniform := by
        apply integral_congr_ae
        filter_upwards [hJ L,hJ T] with u hu hv
        rw [hu,hv]
      rw [← h1,he]
      apply integral_congr_ae
      filter_upwards [hJ L] with u hu
      rw [hu]

end BorsukParity
