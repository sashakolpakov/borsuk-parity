module

public import BorsukParity.AdaptiveEdges
public import BorsukParity.AdaptiveInterpolation
public import BorsukParity.AdaptiveZ
public import BorsukParity.AdaptiveVertex

@[expose] public section

/-! On a cell the two forward endpoint tests use the same affine
minorant. The reflected endpoint tests use the tangent at the other
end, since reflection reverses the order of the endpoints. -/

open Set

namespace BorsukParity.Adaptive

private theorem line_chord {v : Params} {b r k i j : ℕ} (hd : 2 ≤ v.d) (hq : 0 < v.q)
    (hb : 0 < b) (hr : r^2*(v.q^2+b^2) ≤ scale^2*v.q^2) (hi : i ≤ b) (hj : j ≤ b)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (1-u)*v.line b r k (val i) + u*v.line b r k (val j) ≤
      v.Z ((1-u)*val i+u*val j) := by
  let L := tangent v.d scale v.q b r k
  let slope := -(val r)^v.d * scale / v.q
  have hL : L = fun x => L 0 + slope*x := by
    funext x
    unfold L tangent slope val
    ring
  have h := polarZ_affine_concave (Nat.cast_nonneg (α := ℝ) (v.d-1))
    (val_nonneg v.c) (val_nonneg v.A) (val_nonneg v.R) (val v.t) (val v.H)
    (L 0) slope (val_nonneg i) (val_nonneg j) hu
  dsimp only at h
  rw [← hL] at h
  have hu' := sub_nonneg.mpr hu.2
  have hx := add_nonneg (mul_nonneg hu' (val_nonneg i)) (mul_nonneg hu.1 (val_nonneg j))
  have hxb : (1-u)*val i+u*val j ≤ val b :=
    (add_le_add (mul_le_mul_of_nonneg_left (val_mono hi) hu')
      (mul_le_mul_of_nonneg_left (val_mono hj) hu.1)).trans_eq (by ring)
  have ht : L ((1-u)*val i+u*val j) ≤
      balancedCap v.d 1 (((1-u)*val i+u*val j)/val v.q) :=
    tangent_valid v.d scale v.q b r k hd scale_pos hq hb hr _ hx hxb
  unfold Params.line Params.Z polarZ
  unfold L at ht h
  unfold polarZ at h
  linarith only [h,ht]

private theorem reflected {i M : ℕ} (hi : i ≤ M) : val (2*M-i) = 2*val M - val i := by
  unfold val
  rw [Nat.cast_sub (by omega : i ≤ 2*M), Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem cell {v : Params} {a b : Node} (hv : v.valid) (he : v.edge a b) :
    Encloses v.Z (val v.M) (val v.T) (val a.x) (val b.x) (val a.w) (val b.w) := by
  obtain ⟨hd,_,_,_,_,hq,_,_,_,_,_,_,_,_,_,_,_,hB⟩ := hv
  obtain ⟨hab,hb,hw,haL,hbL,haR,hbR,hL,hR,hLa,hLb,hRa,hRb⟩ := he
  have hd' : 2 ≤ v.d := by omega
  have ha := hab.le.trans hb
  have hb' : 0 < b.x := by omega
  have hy : 0 < 2*v.M-a.x := by omega
  have hz : 2*v.M-b.x ≤ 2*v.M-a.x := by omega
  have h₁ := vertex_bound hq hB hab.le haL hLa
  have h₂ := vertex_bound hq hB le_rfl hbL hLb
  have h₃ := vertex_bound hq hB le_rfl haR hRa
  have h₄ := vertex_bound hq hB hz hbR hRb
  simp only [show val 0 = 0 by simp [val],add_zero] at h₁ h₂ h₃ h₄
  apply Encloses.cell (val_mono hab.le) (val_mono hw) h₁ h₂ h₃ h₄
  · intro u hu
    exact line_chord hd' hq hb' hL hab.le le_rfl hu
  · intro u hu
    have h := line_chord (k := a.rk) hd' hq hy hR le_rfl hz hu
    rw [reflected ha,reflected hb,show (1-u)*(2*val v.M-val a.x)+u*(2*val v.M-val b.x) =
      2*val v.M-((1-u)*val a.x+u*val b.x) by ring] at h
    rw [reflected ha,reflected hb]
    exact h

end BorsukParity.Adaptive
