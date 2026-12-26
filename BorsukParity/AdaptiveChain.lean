module

public import BorsukParity.AdaptiveCell

@[expose] public section

/-! A chain runs from zero to the middle of the triangle. Its last
allowance is nonnegative, which also settles pairs of points lying
entirely in the first half. -/

namespace BorsukParity.Adaptive

def Ready (v : Params) : Prop :=
  v.valid ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 2*val v.M →
    2*val v.T ≤ v.Z x + v.Z y

private theorem chain {v : Params} (hv : v.valid) (a b : Node) (bs : List Node)
    (hc : v.check a (b :: bs) = true) :
    ∃ w : ℕ, w ≤ a.w ∧ Encloses v.Z (val v.M) (val v.T) (val a.x) (val v.M)
      (val a.w) (val w) := by
  induction bs generalizing a b with
  | nil =>
    simp only [Params.check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    have h := cell hv hc.1
    rw [hc.2] at h
    exact ⟨b.w,hc.1.2.2.1,h⟩
  | cons c cs ih =>
    rw [Params.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨w,hw,hr⟩ := ih b c hc.2
    have hab := hc.1.2.2.1
    exact ⟨w,hw.trans hab,(cell hv hc.1).join hr (val_mono hab) (val_mono hw)⟩

theorem ready_of_certified {v : Params} {a : Node} {bs : List Node}
    (h : v.certified a bs = true) : Ready v := by
  simp only [Params.certified,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨hv,ha⟩,hc⟩ := h
  refine ⟨hv,?_⟩
  cases bs with
  | nil =>
    simp only [Params.check,beq_iff_eq] at hc
    have hM := hv.2.2.2.2.2.2.2.1
    have := scale_pos
    omega
  | cons b bs =>
    obtain ⟨w,_,he⟩ := chain hv a b bs hc
    rw [ha,show val 0 = 0 by simp [val]] at he
    exact he.triangle (val_nonneg _)

abbrev Ticket := { v : Params // Ready v }

end BorsukParity.Adaptive
