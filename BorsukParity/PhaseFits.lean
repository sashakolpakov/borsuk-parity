module

public import BorsukParity.PhaseLattice
public import BorsukParity.PhaseData
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The phase labels cover all complex triples, including those with zero
coordinates. Compact witnesses give closed labels without choosing a
continuous branch of the argument function. -/

open Set Metric

namespace BorsukParity.Phase

private theorem argument (z : ℂ) (c t : ℝ) (n : ℤ)
    (h : (z.arg-c)/(2*Real.pi/7) = t+7*n) :
    z = (‖z‖:ℂ)*Complex.exp ((c:ℂ)*Complex.I)*phase t := by
  have hh : z.arg = c+2*Real.pi/7*t+n*(2*Real.pi) := by
    rw [div_eq_iff (by positivity)] at h
    linarith only [h]
  have he : Complex.exp ((z.arg:ℂ)*Complex.I) =
      Complex.exp ((c:ℂ)*Complex.I)*phase t := by
    rw [phase,← Complex.exp_add,hh]
    rw [show ((↑(c+2*Real.pi/7*t+n*(2*Real.pi)):ℂ)*Complex.I) =
      (c:ℂ)*Complex.I + (↑(2*Real.pi/7*t):ℂ)*Complex.I +
        (n:ℂ)*(2*Real.pi*Complex.I) by push_cast; ring,
      Complex.exp_add _ ((n:ℂ)*(2*Real.pi*Complex.I)),
      Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [mul_assoc,← he,Complex.norm_mul_exp_arg_mul_I]

theorem fits (z : Fin 3 → ℂ) : ∃ j, Fits j z := by
  let c := (z 2).arg
  obtain ⟨j,p,q,x,y,hx,hy,hw⟩ := lattice (((z 0).arg-c)/(2*Real.pi/7))
    (((z 1).arg-c)/(2*Real.pi/7))
  refine ⟨j,x,y,hw,Complex.exp ((c:ℂ)*Complex.I),Complex.norm_exp_ofReal_mul_I c,
    argument _ _ _ p hx,argument _ _ _ q hy,?_⟩
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

private def witnesses := {w : ℝ × ℝ × ℂ | Window w.1 w.2.1 ∧ ‖w.2.2‖ = 1}

private theorem witnesses_compact : IsCompact witnesses := by
  have hc : IsClosed witnesses := by
    simp only [witnesses,Window,ofPred_and]
    exact ((isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const))).inter
      (isClosed_eq (by fun_prop) continuous_const)
  apply IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (-5/3:ℝ)) (b := 5/3)).prod
      ((isCompact_Icc (a := (-5/3:ℝ)) (b := 5/3)).prod (isCompact_sphere (0:ℂ) 1))) hc
  rintro ⟨x,y,u⟩ ⟨⟨hx,hy,_⟩,hu⟩
  exact ⟨by simpa only [mem_Icc,neg_div] using abs_le.mp hx,
    by simpa only [mem_Icc,neg_div] using abs_le.mp hy, by simpa using hu⟩

theorem closed_fits (j : Fin 7) : IsClosed {z : Fin 3 → ℂ | Fits j z} := by
  let : CompactSpace witnesses := isCompact_iff_compactSpace.mp witnesses_compact
  let K := {p : (Fin 3 → ℂ) × witnesses |
    p.1 0 = (‖p.1 0‖:ℂ)*p.2.val.2.2*phase (j.val+p.2.val.1) ∧
    p.1 1 = (‖p.1 1‖:ℂ)*p.2.val.2.2*phase (3*j.val+p.2.val.2.1) ∧
    p.1 2 = (‖p.1 2‖:ℂ)*p.2.val.2.2}
  have hc : IsClosed K := by
    simp only [K,ofPred_and,phase]
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  have h : {z : Fin 3 → ℂ | Fits j z} = Prod.fst '' K := by
    ext z
    constructor
    · rintro ⟨x,y,hw,u,hu,he⟩
      exact ⟨(z,⟨(x,y,u),hw,hu⟩),he,rfl⟩
    · rintro ⟨⟨z,⟨⟨x,y,u⟩,hw,hu⟩⟩,he,rfl⟩
      exact ⟨x,y,hw,u,hu,he⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace K hc

end BorsukParity.Phase
