module

public import BorsukParity.ProjectorGeometry
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! Eight real coordinates on the centered Hermitian columns. The two
diagonal differences remove the scalar shift. This permits arbitrary
unnormalized vectors in the spanning argument. -/

open scoped InnerProductSpace ComplexConjugate

namespace BorsukParity.ProjectorModel.Columns

noncomputable def coordinates : space →ₗ[ℝ] ℝ × ℝ × ℂ × ℂ × ℂ where
  toFun A := ((A.val 0 0 - A.val 2 2).re, (A.val 1 1 - A.val 2 2).re,
    A.val 0 1, A.val 0 2, A.val 1 2)
  map_add' A B := by
    simp only [Submodule.coe_add, PiLp.add_apply, Prod.mk_add_mk, Complex.sub_re, Complex.add_re]
    congr 1
    · ring
    · congr 1
      ring
  map_smul' r A := by
    simp only [Submodule.coe_smul_of_tower, PiLp.smul_apply, RingHom.id_apply,
      Prod.smul_mk, ← smul_sub, Complex.smul_re]

theorem matrix_entry (x : Vector) (i j : Fin 3) :
    matrix x i j = conj (x i) * x j - (1/3:ℂ) * (if j = i then 1 else 0) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  have h : ⟪x,b i⟫_ℂ = conj (x i) := by
    rw [← inner_conj_symm, EuclideanSpace.basisFun_inner]
  change Q x (b i) j = _
  rw [Q_apply, h]
  simp [b, EuclideanSpace.single, PiLp.single_apply]

private noncomputable def data (x : Vector) : ℝ × ℝ × ℂ × ℂ × ℂ :=
  ((conj (x 0) * x 0 - conj (x 2) * x 2).re, (conj (x 1) * x 1 - conj (x 2) * x 2).re,
   conj (x 0) * x 1, conj (x 0) * x 2, conj (x 1) * x 2)

private theorem unit_data {x : Vector} (hx : ‖x‖ = 1) :
    coordinates (centered x) = data x := by
  simp [coordinates, centered_apply hx, matrix_entry, data]

private theorem smul_data (r : ℝ) (x : Vector) :
    data (r • x) = r^2 • data x := by
  have h (i j : Fin 3) : conj ((r • x) i) * (r • x) j = r^2 • (conj (x i) * x j) := by
    simp only [PiLp.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
      Complex.ofReal_pow]
    ring
  simp only [data, h, ← smul_sub, Complex.smul_re, Prod.smul_mk]

private theorem data_range (x : Vector) : data x ∈ LinearMap.range coordinates := by
  by_cases hx : x = 0
  · subst x
    exact ⟨0, by simp [data]; rfl⟩
  have h := norm_ne_zero_iff.mpr hx
  have hy : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
    (by positivity), inv_mul_cancel₀ h]
  refine ⟨‖x‖^2 • centered (‖x‖⁻¹ • x), ?_⟩
  rw [map_smul, unit_data hy, smul_data, inv_pow, smul_inv_smul₀ (pow_ne_zero 2 h)]

private theorem coordinates_surjective : Function.Surjective coordinates := by
  rintro ⟨a,b,z,w,v⟩
  obtain ⟨X,hX⟩ := data_range !₂[(1:ℂ),z,0]
  obtain ⟨Y,hY⟩ := data_range !₂[(1:ℂ),0,w]
  obtain ⟨Z,hZ⟩ := data_range !₂[(0:ℂ),1,v]
  obtain ⟨D,hD⟩ := data_range !₂[(1:ℂ),0,0]
  obtain ⟨E,hE⟩ := data_range !₂[(0:ℂ),1,0]
  let M := X + Y + Z
  have hM : (coordinates M).2.2 = (z,w,v) := by simp [M,hX,hY,hZ,data]
  have hd : coordinates D = (1,0,0,0,0) := by simp [hD,data]
  have he : coordinates E = (0,1,0,0,0) := by simp [hE,data]
  refine ⟨M + (a-(coordinates M).1) • D + (b-(coordinates M).2.1) • E, ?_⟩
  rw [map_add, map_add, map_smul, map_smul, hd, he]
  generalize coordinates M = m at hM ⊢
  obtain ⟨x,y,m⟩ := m
  change m = (z,w,v) at hM
  subst m
  simp

theorem column_span_lower : 8 ≤ Module.finrank ℝ space := by
  have h := LinearMap.finrank_le_finrank_of_surjective coordinates_surjective
  simpa [Module.finrank_prod] using h

end BorsukParity.ProjectorModel.Columns
