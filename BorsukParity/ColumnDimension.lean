module

public import BorsukParity.ColumnSpan

@[expose] public section

/-! The eight coordinates determine a traceless Hermitian matrix.
Together with the spanning argument this fixes the ambient dimension
of the column model used in the projection results. -/

open Metric
open scoped InnerProductSpace ComplexConjugate

namespace BorsukParity.ProjectorModel.Columns

theorem column_properties (A : space) :
    (∀ i j, conj (A.val i j) = A.val j i) ∧
    (A.val 0 0).re + (A.val 1 1).re + (A.val 2 2).re = 0 := by
  obtain ⟨A,hA⟩ := A
  change (∀ i j, conj (A i j) = A j i) ∧ (A 0 0).re + (A 1 1).re + (A 2 2).re = 0
  unfold space at hA
  induction hA using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,hx,rfl⟩ := h
    constructor
    · intro i j
      simp [matrix_entry,eq_comm,mul_comm]
      split <;> simp [map_ofNat]
    · have he := EuclideanSpace.norm_sq_eq x
      rw [show ‖x‖ = 1 by simpa using hx, Fin.sum_univ_three] at he
      simp only [matrix_entry,ite_true,mul_one,Complex.conj_mul',← Complex.ofReal_pow,
        Complex.sub_re,Complex.ofReal_re]
      norm_num
      linarith
  | zero => simp
  | add A B _ _ hA hB =>
    simp only [PiLp.add_apply, map_add, hA.1, hB.1, Complex.add_re, forall_const, true_and]
    linarith [hA.2,hB.2]
  | smul r A _ hA =>
    constructor
    · intro i j
      simp [Complex.real_smul,hA.1]
    · simp only [PiLp.smul_apply,Complex.smul_re,← smul_add,hA.2,smul_zero]

theorem coordinates_injective : Function.Injective coordinates := by
  apply (injective_iff_map_eq_zero _).mpr
  intro A hA
  obtain ⟨hc,ht⟩ := column_properties A
  simp only [coordinates,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_eq_zero,
    Complex.sub_re] at hA
  obtain ⟨h0,h1,h01,h02,h12⟩ := hA
  have hd (i : Fin 3) : A.val i i = 0 := by
    apply Complex.ext
    · rw [Complex.zero_re]
      fin_cases i <;> simp <;> linarith
    · exact Complex.conj_eq_iff_im.mp (hc i i)
  apply Subtype.ext
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  change A.val i j = 0
  have hji (i j : Fin 3) (h : A.val i j = 0) : A.val j i = 0 := by rw [← hc,h,map_zero]
  fin_cases i <;> fin_cases j <;> first
    | exact hd _
    | exact h01
    | exact h02
    | exact h12
    | exact hji _ _ h01
    | exact hji _ _ h02
    | exact hji _ _ h12

theorem column_dimension : Module.finrank ℝ space = 8 := by
  apply column_span_lower.antisymm'
  simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective coordinates_injective

end BorsukParity.ProjectorModel.Columns
