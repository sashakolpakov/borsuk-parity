module

public import BorsukParity.PhaseData
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Within one phase cell the three differences of argument lie in an
arc shorter than a semicircle. Rotating it into the open right half-plane
makes cancellation impossible for nonnegative coefficients. -/

open scoped ComplexConjugate

namespace BorsukParity.Phase

private theorem common_arc {x y x' y' : ℝ} (h : Window x y) (h' : Window x' y') :
    ∃ t : ℝ, |x'-x-t| ≤ 5/3 ∧ |y'-y-t| ≤ 5/3 ∧ |-t| ≤ 5/3 := by
  simp only [Window,abs_le] at h h'
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩,he,hf⟩ := h
  obtain ⟨⟨ha',hb'⟩,⟨hc',hd'⟩,he',hf'⟩ := h'
  let m := min (min (x'-x) (y'-y)) 0
  have hlow : m ≤ 0 := min_le_right _ _
  have hmin : m ≤ min (x'-x) (y'-y) := min_le_left _ _
  have hin (z : ℝ) (hz : m ≤ z) (hz' : z-10/3 ≤ m) : |z-(m+5/3)| ≤ 5/3 :=
    abs_le.mpr ⟨by linarith only [hz],by linarith only [hz']⟩
  refine ⟨m+5/3,hin _ (hmin.trans (min_le_left _ _)) ?_,
    hin _ (hmin.trans (min_le_right _ _)) ?_,?_⟩
  · exact le_min (le_min (by linarith) (by linarith)) (by linarith)
  · exact le_min (le_min (by linarith) (by linarith)) (by linarith)
  · rw [← zero_sub]
    exact hin 0 hlow (le_min (le_min (by linarith) (by linarith)) (by linarith))

private theorem rotate_phase (x t : ℝ) : phase x * phase (-t) = phase (x-t) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem positive_real {x : ℝ} (h : |x| ≤ 5/3) : 0 < (phase x).re := by
  rw [phase,Complex.exp_ofReal_mul_I_re]
  apply Real.cos_pos_of_mem_Ioo
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor
  · linarith only [Real.pi_pos,mul_le_mul_of_nonneg_left hl Real.pi_pos.le]
  · linarith only [Real.pi_pos,mul_le_mul_of_nonneg_left hu Real.pi_pos.le]

/-- Three phases from a common cell cannot cancel unless all three
nonnegative coefficients vanish. -/
theorem noncancel {x y x' y' a b c : ℝ} (h : Window x y) (h' : Window x' y')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : (a:ℂ)*phase (x'-x)+(b:ℂ)*phase (y'-y)+(c:ℂ) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨t,hx,hy,ht⟩ := common_arc h h'
  have hr := congrArg (fun z : ℂ => (z * phase (-t)).re) he
  simp only [add_mul,mul_assoc,rotate_phase,Complex.add_re,Complex.re_ofReal_mul,
    zero_mul,Complex.zero_re] at hr
  have hA := positive_real hx
  have hB := positive_real hy
  have hC := positive_real ht
  have ma := mul_nonneg ha hA.le
  have mb := mul_nonneg hb hB.le
  have mc := mul_nonneg hc hC.le
  exact ⟨(mul_eq_zero.mp (le_antisymm (by linarith only [hr,mb,mc]) ma)).resolve_right hA.ne',
    (mul_eq_zero.mp (le_antisymm (by linarith only [hr,ma,mc]) mb)).resolve_right hB.ne',
    (mul_eq_zero.mp (le_antisymm (by linarith only [hr,ma,mb]) mc)).resolve_right hC.ne'⟩

private theorem same_offset (t x y : ℝ) : conj (phase (t+x)) * phase (t+y) = phase (y-x) := by
  unfold phase
  rw [← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem product (a b : ℝ) (u v : ℂ) (t x y : ℝ) :
    conj ((a:ℂ)*u*phase (t+x))*((b:ℂ)*v*phase (t+y)) =
      (conj u*v)*(((a*b:ℝ):ℂ)*phase (y-x)) := by
  rw [map_mul,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,← same_offset t]
  ring

/-- Orthogonal triples in the same cell have disjoint coordinate supports. -/
theorem fits_disjoint {j : Fin 7} {z w : Fin 3 → ℂ} (hz : Fits j z) (hw : Fits j w)
    (he : ∑ i, conj (z i)*w i = 0) : ∀ i, z i = 0 ∨ w i = 0 := by
  obtain ⟨x,y,h,u,hu,hz₀,hz₁,hz₂⟩ := hz
  obtain ⟨x',y',h',v,hv,hw₀,hw₁,hw₂⟩ := hw
  have hu' : u ≠ 0 := by intro e; simp [e] at hu
  have hv' : v ≠ 0 := by intro e; simp [e] at hv
  have hne : conj u * v ≠ 0 := mul_ne_zero (by simpa using hu') hv'
  have h₂ : conj ((‖z 2‖:ℂ)*u)*((‖w 2‖:ℂ)*v) =
      (conj u*v)*((‖z 2‖*‖w 2‖:ℝ):ℂ) := by
    rw [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  rw [Fin.sum_univ_three,hz₀,hw₀,hz₁,hw₁,hz₂,hw₂,product,product,h₂,
    ← mul_add,← mul_add] at he
  obtain ⟨ha,hb,hc⟩ := noncancel h h' (by positivity) (by positivity) (by positivity)
    ((mul_eq_zero.mp he).resolve_left hne)
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  simp only [mul_eq_zero,norm_eq_zero] at ha hb hc
  rcases hi with rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hc

end BorsukParity.Phase
