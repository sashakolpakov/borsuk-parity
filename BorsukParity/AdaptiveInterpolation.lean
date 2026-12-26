module

public import BorsukParity.TriangleMesh

@[expose] public section

/-! Nonuniform interpolation for a triangle of admissible arguments.
On the half interval [0,M] a decreasing allowance pays for a possible
shortfall of the reflected value. At a shared endpoint the same
allowance suffices to combine the estimates from both intervals. -/

open Set

namespace BorsukParity.Adaptive

/-- On [a,b] the left values exceed T by at least q and the reflected
values fall short by at most p. For ordered arguments we also record
the sharper estimate for the sum. -/
def Encloses (Z : ℝ → ℝ) (M T a b p q : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc x b,
    T + q ≤ Z x ∧ T ≤ Z (2*M-y) + p ∧ 2*T ≤ Z x + Z (2*M-y)

variable {Z : ℝ → ℝ} {M T a b c p q r ZLa ZLb ZRa ZRb : ℝ}

theorem Encloses.join (hl : Encloses Z M T a b p q) (hr : Encloses Z M T b c q r)
    (hpq : q ≤ p) (hqr : r ≤ q) : Encloses Z M T a c p r := by
  intro x hx y hy
  rcases le_total x b with hxb | hbx
  · rcases le_total y b with hyb | hby
    · obtain ⟨h₁,h₂,h₃⟩ := hl x ⟨hx.1,hxb⟩ y ⟨hy.1,hyb⟩
      exact ⟨(add_le_add le_rfl hqr).trans h₁,h₂,h₃⟩
    · have h₁ := (hl x ⟨hx.1,hxb⟩ x ⟨le_rfl,hxb⟩).1
      have h₂ := (hr y ⟨hby,hy.2⟩ y ⟨le_rfl,hy.2⟩).2.1
      exact ⟨(add_le_add le_rfl hqr).trans h₁,h₂.trans (add_le_add le_rfl hpq),
        by linarith only [h₁,h₂]⟩
  · obtain ⟨h₁,h₂,h₃⟩ := hr x ⟨hbx,hx.2⟩ y hy
    exact ⟨h₁,h₂.trans (add_le_add le_rfl hpq),h₃⟩

theorem Encloses.triangle (h : Encloses Z M T 0 M p q) (hq : 0 ≤ q) :
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 2*M → 2*T ≤ Z x + Z y := by
  have step (x y : ℝ) (hx : 0 ≤ x) (hxy : x+y ≤ 2*M) (hy : M ≤ y) :
      2*T ≤ Z x + Z y := by
    have hh := (h x ⟨hx,by linarith⟩ (2*M-y) ⟨by linarith,by linarith⟩).2.2
    rwa [sub_sub_cancel] at hh
  intro x y hx hy hxy
  rcases le_total M y with hmy | hym
  · exact step x y hx hxy hmy
  rcases le_total M x with hmx | hxm
  · rw [add_comm (Z x)]
    exact step y x hy (by rwa [add_comm]) hmx
  have h₁ := (h x ⟨hx,hxm⟩ x ⟨le_rfl,hxm⟩).1
  have h₂ := (h y ⟨hy,hym⟩ y ⟨le_rfl,hym⟩).1
  linarith only [h₁,h₂,hq]

private theorem segment_pair {x y : ℝ} (hab : a ≤ b) (hx : x ∈ Icc a b) (hy : y ∈ Icc x b) :
    ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, s ≤ t ∧
      x = (1-s)*a+s*b ∧ y = (1-t)*a+t*b := by
  rcases eq_or_lt_of_le hab with he | he
  · have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    exact ⟨0,hz,0,hz,le_rfl,by linarith [hx.1,hx.2],by linarith [hx.1,hy.1,hy.2]⟩
  have hp := sub_pos.mpr he
  have repr (z : ℝ) : z = (1-(z-a)/(b-a))*a + (z-a)/(b-a)*b := by
    field_simp
    ring
  refine ⟨(x-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr hx.1) hp.le,
    (div_le_one hp).mpr (sub_le_sub hx.2 le_rfl)⟩,
    (y-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr (hx.1.trans hy.1)) hp.le,
    (div_le_one hp).mpr (sub_le_sub hy.2 le_rfl)⟩,?_,repr x,repr y⟩
  exact div_le_div_of_nonneg_right (sub_le_sub hy.1 le_rfl) hp.le

/-- The two chords are independent lower bounds. In particular, the
endpoint estimates can be rounded separately on consecutive cells. -/
theorem Encloses.cell (hab : a ≤ b) (hpq : q ≤ p)
    (hLa : T+p ≤ ZLa) (hLb : T+q ≤ ZLb) (hRa : T ≤ ZRa+p) (hRb : T ≤ ZRb+q)
    (hL : ∀ t ∈ Icc (0:ℝ) 1, (1-t)*ZLa + t*ZLb ≤ Z ((1-t)*a+t*b))
    (hR : ∀ t ∈ Icc (0:ℝ) 1, (1-t)*ZRa + t*ZRb ≤ Z (2*M-((1-t)*a+t*b))) :
    Encloses Z M T a b p q := by
  intro x hx y hy
  obtain ⟨s,hs,t,ht,hst,rfl,rfl⟩ := segment_pair hab hx hy
  have hl := add_le_add (mul_le_mul_of_nonneg_left hLa (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left hLb hs.1) |>.trans (hL s hs)
  have hr := add_le_add (mul_le_mul_of_nonneg_left hRa (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hRb ht.1)
  refine ⟨?_,?_,?_⟩
  · linarith only [hl,mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hpq)]
  · linarith only [hr,hR t ht,mul_nonneg ht.1 (sub_nonneg.mpr hpq)]
  · linarith only [hl,hr,hR t ht,mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hpq)]

end BorsukParity.Adaptive
