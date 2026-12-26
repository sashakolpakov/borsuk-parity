module

public import BorsukParity.VectorSpectrum
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-! Multiplication by the position vector is an isometry from scalar
fields to vector fields on the unit sphere. Its adjoint extracts the
radial component. Each operator raises polynomial degree by at most one. -/

open MeasureTheory Set Filter Metric
open scoped InnerProductSpace

namespace BorsukParity.Spherical

open SphereLaw
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem lift_mem (x : Space E ℝ) :
    MemLp (fun u : Directions E => x u • (u:E)) 2 uniform := by
  refine (Lp.memLp x).of_le
    ((Lp.aestronglyMeasurable x).smul continuous_subtype_val.aestronglyMeasurable) ?_
  filter_upwards with u
  rw [norm_smul,u.property,mul_one]

def radial (x : Space E ℝ) : Space E E := (lift_mem x).toLp _

private theorem radial_ae (x : Space E ℝ) :
    radial x =ᵐ[uniform] fun u : Directions E => x u • (u:E) :=
  (lift_mem x).coeFn_toLp

def radialIsometry : Space E ℝ →ₗᵢ[ℝ] Space E E where
  toFun := radial
  map_add' x y := by
    apply Lp.ext
    filter_upwards [radial_ae (x+y),Lp.coeFn_add x y,Lp.coeFn_add (radial x) (radial y),
      radial_ae x,radial_ae y] with u ha hb hc hd he
    rw [ha,hb,hc,Pi.add_apply,Pi.add_apply,hd,he,add_smul]
  map_smul' c x := by
    change radial (c • x) = c • radial x
    apply Lp.ext
    filter_upwards [radial_ae (c • x),Lp.coeFn_smul c x,Lp.coeFn_smul c (radial x),
      radial_ae x] with u ha hb hc hd
    rw [ha,hb,hc,Pi.smul_apply,Pi.smul_apply,hd,smul_eq_mul,smul_smul]
  norm_map' x := by
    change ‖radial x‖ = ‖x‖
    rw [Lp.norm_def,Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [radial_ae x] with u hu
    rw [hu,norm_smul,u.property,mul_one]

/-- Multiply a scalar field by the position vector. -/
def lift (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] :
    Space E ℝ →L[ℝ] Space E E := radialIsometry.toContinuousLinearMap

theorem lift_ae (x : Space E ℝ) :
    lift E x =ᵐ[uniform] fun u : Directions E => x u • (u:E) := radial_ae x

theorem lift_norm (x : Space E ℝ) : ‖lift E x‖ = ‖x‖ := radialIsometry.norm_map x

/-- The adjoint takes the component of a vector field along the radius. -/
theorem drop_ae (x : Space E E) :
    (lift E).adjoint x =ᵐ[uniform] fun u : Directions E => ⟪(u:E),x u⟫_ℝ := by
  have hm : MemLp (fun u : Directions E => ⟪(u:E),x u⟫_ℝ) 2 uniform := by
    refine (Lp.memLp x).of_le
      (continuous_subtype_val.aestronglyMeasurable.inner (Lp.aestronglyMeasurable x)) ?_
    filter_upwards with u
    exact (norm_inner_le_norm (𝕜 := ℝ) (u:E) (x u)).trans_eq (by rw [u.property,one_mul])
  have he : (lift E).adjoint x = hm.toLp _ := by
    apply ext_inner_left ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [lift_ae y,hm.coeFn_toLp] with u hy hx
    rw [hy,hx,real_inner_smul_left,Real.inner_apply,mul_comm]
  rw [he]
  exact hm.coeFn_toLp

variable {G H : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A product of one linear height with a power is a directional derivative
of a higher power, divided by its positive degree. Difference quotients stay
inside the subspace, which is closed in L². -/
private theorem mixed_power (w v : E) (k : ℕ) (g : G) :
    ∃ x : Space E G, x ∈ Degree.below power (k+2) ∧
      x =ᵐ[uniform] fun u : Directions E => (⟪(u:E),w⟫_ℝ^k * ⟪(u:E),v⟫_ℝ) • g := by
  let : CompactSpace (Directions E) := by
    apply isCompact_iff_compactSpace.mp
    change IsCompact ({u : E | ‖u‖ = 1} : Set E)
    rw [show {u : E | ‖u‖ = 1} = sphere (0 : E) 1 by ext u; simp]
    exact isCompact_sphere _ _
  let A : E →ₗ[ℝ] C(Directions E,ℝ) :=
    { toFun := fun w => ⟨fun u => ⟪(u:E),w⟫_ℝ, continuous_subtype_val.inner continuous_const⟩
      map_add' := fun _ _ => ContinuousMap.ext fun _ => inner_add_right _ _ _
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => real_inner_smul_right _ _ _ }
  let S := ((ContinuousLinearMap.id ℝ ℝ).smulRight g).compLeftContinuous ℝ (Directions E)
  let T : C(Directions E,ℝ) →L[ℝ] Space E G := (ContinuousMap.toLp 2 uniform ℝ).comp S
  have hT (f : C(Directions E,ℝ)) : T f =ᵐ[uniform] fun u => f u • g :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) uniform (S f)
  refine ⟨T (A w ^ k * A v),?_,?_⟩
  · let U : Submodule ℝ (Space E G) := Degree.below power (k+2)
    have hm (t : ℝ) : T ((A w + t • A v) ^ (k+1)) ∈ U := by
      have he : T ((A w + t • A v) ^ (k+1)) = power (k+1) (w+t • v,g) := by
        rw [← map_smul,← map_add]
        apply Lp.ext
        refine (hT _).trans (EventuallyEq.trans ?_ (power_ae _ _).symm)
        filter_upwards with u
        rw [ContinuousMap.pow_apply]
        rfl
      rw [he]
      exact Degree.gen power (by omega) _
    have h : HasDerivAt (fun t : ℝ => A w + t • A v) (A v) 0 := by
      have h' := (hasDerivAt_const (0:ℝ) (A w)).add ((hasDerivAt_id' (0:ℝ)).smul_const (A v))
      rw [one_smul,zero_add] at h'
      exact h'
    have hd := T.hasFDerivAt.comp_hasDerivAt (0:ℝ) (h.fun_pow (k+1))
    simp only [zero_smul,add_zero,Nat.add_sub_cancel,mul_assoc] at hd
    rw [← nsmul_eq_mul,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ] at hd
    apply (U.smul_mem_iff (by positivity : ((k+1 : ℕ) : ℝ) ≠ 0)).mp
    apply (Degree.closed _ _).mem_of_tendsto hd.tendsto_slope
    filter_upwards with t
    rw [slope_def_module]
    exact U.smul_mem _ (U.sub_mem (hm t) (hm 0))
  · refine (hT _).trans ?_
    filter_upwards with u
    rw [ContinuousMap.mul_apply,ContinuousMap.pow_apply]
    rfl

private theorem degree_shift (L : Space E G →L[ℝ] Space E H)
    (hl : ∀ k (i : E × G), L (power k i) ∈ Degree.below power (k+2))
    {j : ℕ} {x : Space E G} (hx : x ∈ Degree.below power j) :
    L x ∈ Degree.below power (j+1) := by
  let U : Submodule ℝ (Space E H) := Degree.below power (j+1)
  have hle : Degree.below power j ≤ U.comap L.toLinearMap := by
    apply Degree.below_le power ((Degree.closed _ _).preimage L.continuous)
    intro k hk i
    exact Degree.mono power (by omega : k+2 ≤ j+1) (hl k i)
  exact hle hx

/-- The lift increases the degree bound by at most one. Expand the
position vector in an orthonormal basis to isolate one height at a time. -/
theorem lift_below {j : ℕ} {x : Space E ℝ} (hx : x ∈ Degree.below power j) :
    lift E x ∈ Degree.below power (j+1) := by
  refine degree_shift (lift E) ?_ hx
  intro k i
  let e := stdOrthonormalBasis ℝ E
  choose f hf hfa using fun l => mixed_power i.1 (e l) k (i.2 • e l)
  have he : lift E (power k i) = ∑ l, f l := by
    apply Lp.ext
    filter_upwards [lift_ae (power k i),power_ae k i,Lp.coeFn_fun_finsetSum Finset.univ f,
      ae_all_iff.mpr hfa] with u hu hp hs hl
    rw [hu,hp,hs]
    simp_rw [hl]
    have hb : ∑ l, ⟪(u:E),e l⟫_ℝ • e l = (u:E) := by
      simpa only [real_inner_comm (u:E)] using e.sum_repr' (u:E)
    calc
      _ = ∑ l, (⟪(u:E),i.1⟫_ℝ ^ k • i.2) • (⟪(u:E),e l⟫_ℝ • e l) := by rw [← Finset.smul_sum,hb]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l _
        rw [smul_eq_mul,smul_smul,smul_smul,mul_right_comm]
  rw [he]
  exact Submodule.sum_mem _ fun l _ => hf l

/-- Taking the radial component increases the degree bound by at most one. -/
theorem drop_below {j : ℕ} {x : Space E E} (hx : x ∈ Degree.below power j) :
    (lift E).adjoint x ∈ Degree.below power (j+1) := by
  refine degree_shift (lift E).adjoint ?_ hx
  intro k i
  obtain ⟨f,hf,hfa⟩ := mixed_power i.1 i.2 k (1:ℝ)
  have he : (lift E).adjoint (power k i) = f := by
    apply Lp.ext
    filter_upwards [drop_ae (power k i),power_ae k i,hfa] with u hu hp hm
    rw [hu,hp,hm,real_inner_smul_right,smul_eq_mul,mul_one]
  exact he.symm ▸ hf

end
end BorsukParity.Spherical
