module

public import BorsukParity.SphereLift
public import BorsukParity.SphereSymmetry

@[expose] public section

/-! Multiplication by the position vector exchanges parity. The two
degree bounds for this operator and its adjoint therefore leave just
the two adjacent degrees, or only degree one for a constant field. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace BorsukParity.Spherical

open SphereLaw
noncomputable section

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- Orthogonal projection onto the layer of degree j. -/
def band (j : ℕ) : Space E G →L[ℝ] Space E G := (Degree.layer power j).starProjection

theorem band_mem (j : ℕ) (x : Space E G) : band j x ∈ Degree.layer power j :=
  (Degree.layer power j).starProjection_apply_mem x

theorem band_symm (j : ℕ) (x y : Space E G) : ⟪band j x,y⟫_ℝ = ⟪x,band j y⟫_ℝ :=
  (Degree.layer power j).inner_starProjection_left_eq_right x y

theorem inner_band {j : ℕ} {x : Space E G} (hx : x ∈ Degree.layer power j) (y : Space E G) :
    ⟪x,band j y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [← band_symm]
  exact congrArg (fun z => ⟪z,y⟫_ℝ) (Submodule.starProjection_eq_self_iff.mpr hx)

private theorem reverse_preserves :
    MeasurePreserving (rotate (LinearIsometryEquiv.neg (E := E) ℝ)) uniform uniform :=
  ⟨rotate_meas _,uniform_rotate _⟩

private def flipField : Space E G →ₗᵢ[ℝ] Space E G :=
  Lp.compMeasurePreservingₗᵢ ℝ _ reverse_preserves

omit [FiniteDimensional ℝ G] in
private theorem flip_ae (x : Space E G) :
    flipField x =ᵐ[uniform] fun u => x (rotate (LinearIsometryEquiv.neg ℝ) u) :=
  Lp.coeFn_compMeasurePreserving x reverse_preserves

omit [FiniteDimensional ℝ G] in
private theorem flip_symm (x y : Space E G) :
    ⟪flipField x,y⟫_ℝ = ⟪x,flipField y⟫_ℝ := by
  have hi : flipField (flipField y) = y := by
    apply Lp.ext
    filter_upwards [flip_ae (flipField y),reverse_preserves.quasiMeasurePreserving.ae (flip_ae y)]
      with u hu hv
    rw [hu,hv]
    exact congrArg y (Subtype.ext (neg_neg (u:E)))
  exact (congrArg (fun z => ⟪flipField x,z⟫_ℝ) hi.symm).trans
    (flipField.inner_map_map x (flipField y))

omit [FiniteDimensional ℝ G] in
private theorem flip_layer {j : ℕ} {x : Space E G} (hx : x ∈ Degree.layer power j) :
    flipField x = (-1:ℝ)^j • x := by
  refine Degree.eigen power (K := flipField.toContinuousLinearMap) (e := fun k => (-1:ℝ)^k)
    flip_symm ?_ j hx
  intro k i
  have he : flipField (power k i) = (-1:ℝ)^k • power k i := by
    apply Lp.ext
    filter_upwards [flip_ae (power k i),
      reverse_preserves.quasiMeasurePreserving.ae (power_ae k i),
      Lp.coeFn_smul ((-1:ℝ)^k) (power k i),power_ae k i] with u hu hr hs hp
    rw [hu,hr,hs,Pi.smul_apply,hp]
    change ⟪-(u:E),i.1⟫_ℝ ^ k • i.2 = _
    rw [inner_neg_left,neg_eq_neg_one_mul,mul_pow,mul_smul]
  change flipField (power k i) - (-1:ℝ)^k • power k i ∈ _
  rw [he,sub_self]
  exact Submodule.zero_mem _

/-- Opposite parity forces the scalar and vector components of equal
degree to pair to zero after lifting. -/
theorem lift_diagonal {j : ℕ} {x : Space E ℝ} {y : Space E E}
    (hx : x ∈ Degree.layer power j) (hy : y ∈ Degree.layer power j) :
    ⟪lift E x,y⟫_ℝ = 0 := by
  have he : flipField (lift E x) = -(lift E (flipField x)) := by
    apply Lp.ext
    filter_upwards [flip_ae (lift E x),reverse_preserves.quasiMeasurePreserving.ae (lift_ae x),
      Lp.coeFn_neg (lift E (flipField x)),lift_ae (flipField x),flip_ae x] with u hu hr hs hl hx'
    rw [hu,hr,hs,Pi.neg_apply,hl,hx']
    exact smul_neg _ _
  have hi := flip_symm (lift E x) y
  rw [he,flip_layer hx,flip_layer hy,map_smul,inner_neg_left,real_inner_smul_left,
    real_inner_smul_right] at hi
  have hz : (-1:ℝ)^j * ⟪lift E x,y⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by norm_num))

private theorem ext_layers {x y : Space E G}
    (h : ∀ j z, z ∈ Degree.layer power j → ⟪z,x⟫_ℝ = ⟪z,y⟫_ℝ) : x = y := by
  let W : Submodule ℝ (Space E G) := (ℝ ∙ (x-y))ᗮ
  have hle : (⨆ j, Degree.layer power j) ≤ W := by
    refine iSup_le fun j z hz => Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_
    rw [inner_sub_right,h j z hz,sub_self]
  have hd : x-y ∈ (⨆ j, Degree.layer power j).topologicalClosure :=
    Degree.total power vector_density Submodule.mem_top
  have hm : x-y ∈ W := Submodule.topologicalClosure_minimal _ hle
    (Submodule.isClosed_orthogonal _) hd
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hm))

private theorem inner_band_ne {i j : ℕ} {z : Space E G} (hz : z ∈ Degree.layer power i)
    (hij : i ≠ j) (x : Space E G) : ⟪z,band j x⟫_ℝ = 0 :=
  Degree.ortho power hij ⟨z,hz⟩ ⟨_,band_mem j x⟩

private theorem split_neighbors {k : ℕ} (x : Space E G)
    (h : ∀ j z, z ∈ Degree.layer power j → j ≠ k+1 → k ≠ j+1 → ⟪z,x⟫_ℝ = 0) :
    x = band (k+1) x + if k = 0 then 0 else band (k-1) x := by
  apply ext_layers
  intro j z hz
  rw [inner_add_right]
  by_cases hk : k = 0
  · rw [ite_eq_left hk,inner_zero_right,add_zero]
    by_cases hj : j = k+1
    · subst j
      exact (inner_band hz x).symm
    · rw [inner_band_ne hz hj,h j z hz hj (by omega)]
  rw [ite_eq_right hk]
  by_cases hj : j = k+1
  · subst j
    rw [inner_band hz,inner_band_ne hz (by omega : k+1 ≠ k-1),add_zero]
  rw [inner_band_ne hz hj,zero_add]
  by_cases hj' : j = k-1
  · subst j
    exact (inner_band hz x).symm
  · rw [inner_band_ne hz hj',h j z hz hj (by omega)]

private theorem lift_off_neighbors {k j : ℕ} {x : Space E ℝ} {y : Space E E}
    (hx : x ∈ Degree.layer power k) (hy : y ∈ Degree.layer power j)
    (hjk : j ≠ k+1) (hkj : k ≠ j+1) : ⟪lift E x,y⟫_ℝ = 0 := by
  rcases lt_trichotomy k j with h|h|h
  · exact ((Degree.below power j).mem_orthogonal y).mp hy.2 _
      (Degree.mono power (by omega : k+1+1 ≤ j) (lift_below hx.1))
  · subst j
    exact lift_diagonal hx hy
  · rw [← ContinuousLinearMap.adjoint_inner_right]
    exact ((Degree.below power k).mem_orthogonal' x).mp hx.2 _
      (Degree.mono power (by omega : j+1+1 ≤ k) (drop_below hy.1))

/-- The lift of a pure degree has only its neighboring degrees. -/
theorem lift_split {k : ℕ} {x : Space E ℝ} (hx : x ∈ Degree.layer power k) :
    lift E x = band (k+1) (lift E x) + if k = 0 then 0 else band (k-1) (lift E x) := by
  apply split_neighbors
  intro j z hz hj hk
  rw [real_inner_comm]
  exact lift_off_neighbors hx hz hj hk

/-- The same two neighboring degrees describe the radial component. -/
theorem drop_split {j : ℕ} {y : Space E E} (hy : y ∈ Degree.layer power j) :
    (lift E).adjoint y = band (j+1) ((lift E).adjoint y) +
      if j = 0 then 0 else band (j-1) ((lift E).adjoint y) := by
  apply split_neighbors
  intro k x hx hk hj
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact lift_off_neighbors hx hy hj hk

end
end BorsukParity.Spherical
