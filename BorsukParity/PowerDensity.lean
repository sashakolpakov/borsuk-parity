module

public import BorsukParity.SphereLaw
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section

/-! Powers of the linear height functions on the unit sphere are total in
real L². The proof first works in the uniform norm. Differentiating the
power of a moving height function lets us multiply by one extra linear
factor at a time. The resulting algebra separates points, so the real
Stone–Weierstrass theorem applies. -/

open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal

namespace BorsukParity

section Algebra

variable {X F : Type*} [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup F] [Module ℝ F] (A : F →ₗ[ℝ] C(X,ℝ))

private def zeroOnPowers (L : C(X,ℝ) →L[ℝ] ℝ) : Prop :=
  ∀ (w : F) (j : ℕ), L (A w ^ j) = 0

/-- Differentiate at zero in the direction v. The derivative brings
down one factor of A v and a nonzero numerical coefficient. -/
private theorem multiply_height {L : C(X,ℝ) →L[ℝ] ℝ} (hL : zeroOnPowers A L)
    (v w : F) (j : ℕ) : L (A v * A w ^ j) = 0 := by
  have h : HasDerivAt (fun t : ℝ => A w + t • A v) (A v) 0 := by
    have h' := (hasDerivAt_const (0:ℝ) (A w)).add ((hasDerivAt_id' (0:ℝ)).smul_const (A v))
    rw [one_smul,zero_add] at h'
    exact h'
  have hd := L.hasFDerivAt.comp_hasDerivAt (0:ℝ) (h.fun_pow (j+1))
  have hz : L ∘ (fun t : ℝ => (A w + t • A v) ^ (j+1)) = fun _ => 0 := by
    funext t
    simpa only [Function.comp_apply,map_add,map_smul] using hL (w+t • v) (j+1)
  rw [hz] at hd
  have he := hd.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  simp only [zero_smul,add_zero,Nat.add_sub_cancel, mul_assoc] at he
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm (A w ^ j)] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

/-- Multiplication by each member preserves vanishing on all powers.
The condition is stable under composition of the multiplication maps. -/
private def powerMultipliers : Subalgebra ℝ C(X,ℝ) where
  carrier := {g | ∀ L, zeroOnPowers A L →
    zeroOnPowers A (L.comp (ContinuousLinearMap.mul ℝ C(X,ℝ) g))}
  add_mem' := by
    intro g k hg hk L hL w j
    change L ((g+k) * A w ^ j) = 0
    rw [add_mul,map_add]
    exact (congrArg₂ (· + ·) (hg L hL w j) (hk L hL w j)).trans (add_zero _)
  mul_mem' := by
    intro g k hg hk L hL w j
    change L ((g*k) * A w ^ j) = 0
    rw [mul_assoc]
    exact hk _ (hg L hL) w j
  algebraMap_mem' := by
    intro r L hL w j
    change L (algebraMap ℝ C(X,ℝ) r * A w ^ j) = 0
    rw [← Algebra.smul_def,map_smul,hL w j,smul_zero]

/-- A continuous functional vanishing on the powers vanishes identically
if the original linear family separates points. -/
private theorem continuous_power_density
    (hsep : ∀ x y : X, x ≠ y → ∃ w, A w x ≠ A w y)
    (L : C(X,ℝ) →L[ℝ] ℝ) (hL : zeroOnPowers A L) (g : C(X,ℝ)) : L g = 0 := by
  let B := powerMultipliers A
  have hmem (v : F) : A v ∈ B := by
    intro M hM w j
    exact multiply_height A hM v w j
  have hs : B.SeparatesPoints := by
    intro x y hxy
    obtain ⟨w,hw⟩ := hsep x y hxy
    exact ⟨_,⟨A w,hmem w,rfl⟩,hw⟩
  have hg : g ∈ closure (B : Set C(X,ℝ)) :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints B hs g
  have hsub : (B : Set C(X,ℝ)) ⊆ {f | L f = 0} := by
    intro f hf
    have h0 : L (f * A 0 ^ 0) = 0 := hf L hL 0 0
    change L f = 0
    simpa only [pow_zero,mul_one] using h0
  exact closure_minimal hsub (isClosed_eq L.continuous continuous_const) hg

end Algebra

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure (Directions E)} [IsProbabilityMeasure μ]

/-- For any probability measure on directions, an L² function with zero
moments against all powers of all linear heights is zero almost everywhere. -/
theorem power_density (f : Lp ℝ 2 μ)
    (hf : ∀ (w : E) (j : ℕ), (∫ u, f u * ⟪(u:E),w⟫_ℝ ^ j ∂μ) = 0) : f = 0 := by
  let : CompactSpace (Directions E) := by
    apply isCompact_iff_compactSpace.mp
    have he : {u : E | ‖u‖ = 1} = sphere (0 : E) 1 := by ext u; simp
    change IsCompact ({u : E | ‖u‖ = 1} : Set E)
    rw [he]
    exact isCompact_sphere _ _
  let A : E →ₗ[ℝ] C(Directions E,ℝ) :=
    { toFun := fun w => ⟨fun u => ⟪(u:E),w⟫_ℝ, continuous_subtype_val.inner continuous_const⟩
      map_add' := fun x y => ContinuousMap.ext fun u => inner_add_right _ _ _
      map_smul' := fun c x => ContinuousMap.ext fun u => real_inner_smul_right _ _ _ }
  have hsep (u v : Directions E) (huv : u ≠ v) : ∃ w, A w u ≠ A w v := by
    refine ⟨(u:E)-v,fun he => huv (Subtype.ext ?_)⟩
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left,sub_eq_zero]
    exact he
  let T : C(Directions E,ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  let L := (innerSL ℝ f).comp T
  have hL : zeroOnPowers A L := by
    intro w j
    change ⟪f,T (A w ^ j)⟫_ℝ = 0
    rw [MeasureTheory.L2.inner_def,← hf w j]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (A w ^ j)] with u hu
    change T (A w ^ j) u = (A w ^ j) u at hu
    rw [hu,Real.inner_apply,ContinuousMap.pow_apply]
    rfl
  have hd : DenseRange T := ContinuousMap.toLp_denseRange (p := 2) ℝ μ ℝ (by norm_num)
  have hm : Set.range T ⊆ {g | ⟪f,g⟫_ℝ = 0} := by
    rintro _ ⟨g,rfl⟩
    exact continuous_power_density A hsep L hL g
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  exact closure_minimal hm (isClosed_eq (continuous_const.inner continuous_id) continuous_const) (hd f)

end BorsukParity
