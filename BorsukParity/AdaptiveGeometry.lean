module

public import BorsukParity.AdaptiveData
public import BorsukParity.NarrowCap
public import BorsukParity.WidthAverage

@[expose] public section

/-! Geometric parameters for the finite patch certificates. The ratio of
normalizing integrals has two initial values. Rounding both initial values
and every subsequent step upwards bounds the mean width on the tangent
sphere uniformly in the dimension. -/

namespace BorsukParity.Adaptive
open SphereLaw TrialData.CapArithmetic

private theorem ceil_div (a b : ℕ) (hb : 0 < b) :
    (a:ℝ)/b ≤ (↑(a/b+1) : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))).le

theorem width_bound (n : ℕ) :
    mass ((n:ℝ)+2)/mass ((n:ℝ)+2+1) ≤ (rho n:ℝ)/scale := by
  have hs : 0 < (scale:ℝ) := by unfold scale; positivity
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · rw [Nat.cast_zero,zero_add,width_ratio_two,
        show rho 0 = p*scale/(2*10^45)+1 by rfl]
      apply le_trans _ (div_le_div_of_nonneg_right (ceil_div _ _ (by positivity)) hs.le)
      push_cast
      calc
        Real.pi/2 ≤ ((p:ℝ)/10^45)/2 := by gcongr; exact pi_bound.le
        _ = _ := by field_simp; ring
    · rw [Nat.cast_one,show (1:ℝ)+2 = 3 by norm_num,width_ratio_three,
        show rho 1 = 4*10^20*scale/314159265358979323846 + 1 by rfl]
      apply le_trans _ (div_le_div_of_nonneg_right (ceil_div _ _ (by positivity)) hs.le)
      push_cast
      calc
        4/Real.pi ≤ 4/3.14159265358979323846 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d20.le
        _ = _ := by field_simp; norm_num
    · have hi := ih n (by omega)
      change mass (((n+2:ℕ):ℝ)+2)/mass (((n+2:ℕ):ℝ)+2+1) ≤ (rho (n+2):ℝ)/scale
      have hd : 2 ≤ (n:ℝ)+2 := by simp
      rw [show rho (n+2) = rho n * ((n+2)^2-1)/(n+2)^2 + 1 by rfl,
        Nat.cast_add,Nat.cast_ofNat,width_ratio_step hd]
      have hp : 0 ≤ 1-1/((n:ℝ)+2)^2 := by
        rw [sub_nonneg,div_le_iff₀ (by positivity)]
        nlinarith
      refine (mul_le_mul_of_nonneg_left hi hp).trans ?_
      apply le_trans _ (div_le_div_of_nonneg_right (ceil_div _ _ (by positivity)) hs.le)
      push_cast [Nat.cast_sub (show 1 ≤ (n+2)^2 from Nat.succ_le_of_lt (by positivity))]
      exact le_of_eq (by field_simp)

/-- The real inequalities required by the support estimate and the
two-sided patch bound, with every parameter read from the integer row. -/
structure Geometry (v : Params) : Prop where
  hd : 14 ≤ v.d
  hr : 0 < val v.r
  hr' : (1+2*val v.r)^2 < 2
  haux : 0 < val v.s
  haux' : ((v.d:ℝ)-1)/v.d ≤ 2*(val v.s)^2
  hq : 0 < val v.q
  hq' : (val v.q)^2 + (val v.r+val v.s)^2 ≤ 1
  hM : 1+2*val v.r ≤ 2*val v.M
  hc' : val v.c ≤ 1-(1+2*val v.r)^2/2
  hstar : val v.cs ≤ 1-(1+Real.sqrt (2+2*val v.t)*val v.r)^2/2
  hH : 1/2 + mass v.d/mass ((v.d:ℝ)+1)*val v.r/Real.sqrt 2 ≤ val v.H
  ht : 0 < val v.t
  hl : 1/3 ≤ (val v.t)^2
  hu : (val v.t)^2 ≤ 2/5
  hquart : 4*(val v.t)^4+(3*(↑(v.d-1):ℝ)-6)*(val v.t)^2 ≤ (↑(v.d-1):ℝ)
  hp : (v.success:ℝ)/10^50 ≤ 2*val v.T / mass v.d

private theorem scale_real_pos : 0 < (scale:ℝ) := Nat.cast_pos.mpr scale_pos

private theorem center_bound {v : Params} (hd : 14 ≤ v.d)
    (hH : scale*root2+2*rho (v.d-2)*v.r ≤ 2*v.H*root2) :
    1/2 + mass v.d/mass ((v.d:ℝ)+1)*val v.r/Real.sqrt 2 ≤ val v.H := by
  have hs := scale_real_pos
  have hd' : (↑(v.d-2):ℝ)+2 = v.d := by exact_mod_cast (show v.d-2+2=v.d by omega)
  have hw := width_bound (v.d-2)
  rw [hd'] at hw
  have hr : 0 < (root2:ℝ) := by unfold root2; positivity
  have h₂ : val root2 ≤ Real.sqrt 2 := by
    apply (sq_le_sq₀ (val_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num),val,div_pow,div_le_iff₀ (by positivity)]
    exact_mod_cast (show root2^2 ≤ 2*scale^2 by decide +kernel)
  have h : 1/2 + val (rho (v.d-2))*val v.r/val root2 ≤ val v.H := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr hH
    push_cast at h'
    unfold val
    field_simp
    linarith only [h']
  apply le_trans _ h
  apply add_le_add le_rfl
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw (val_nonneg _))
    (Real.sqrt_nonneg _)).trans (div_le_div_of_nonneg_left
      (mul_nonneg (val_nonneg _) (val_nonneg _)) (by unfold val; positivity) h₂)

private theorem success_bound {v : Params} (hd : 14 ≤ v.d)
    (hp : v.success*Q*scale ≤ v.T*normal (v.d-2)*10^50) :
    (v.success:ℝ)/10^50 ≤ 2*val v.T / mass v.d := by
  have hs := scale_real_pos
  have hQ := Q_pos
  have hd' : (↑(v.d-2):ℝ)+2 = v.d := by exact_mod_cast (show v.d-2+2=v.d by omega)
  have hn := normal_bound (v.d-2)
  rw [hd'] at hn
  calc
    _ ≤ val v.T * ((normal (v.d-2):ℝ)/Q) := by
      have h := Nat.cast_le (α := ℝ) |>.mpr hp
      push_cast at h
      unfold val
      field_simp
      linarith only [h]
    _ ≤ val v.T * (2/mass v.d) := mul_le_mul_of_nonneg_left hn (val_nonneg _)
    _ = _ := by ring

private theorem star_bound {v : Params} (hg : (2*scale+2*v.t)*scale ≤ v.g^2)
    (hc : 2*v.cs*scale^3+(scale^2+v.g*v.r)^2 ≤ 2*scale^4) :
    val v.cs ≤ 1-(1+Real.sqrt (2+2*val v.t)*val v.r)^2/2 := by
  have hs := scale_real_pos
  have hg' : Real.sqrt (2+2*val v.t) ≤ val v.g := by
    have h := Nat.cast_le (α := ℝ) |>.mpr hg
    push_cast at h
    apply Real.sqrt_le_iff.mpr
    refine ⟨val_nonneg _,?_⟩
    unfold val
    field_simp
    linarith only [h]
  have h : val v.cs ≤ 1-(1+val v.g*val v.r)^2/2 := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr hc
    push_cast at h'
    unfold val
    field_simp
    linarith only [h']
  have hr := val_nonneg v.r
  exact h.trans (sub_le_sub_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right hg' hr)) 2)
    (by norm_num)) 1)

theorem geometry {v : Params} (hv : v.valid) : Geometry v := by
  obtain ⟨hd,hr,hr',hs,hs',hq,hq',hM,ht,hl,hu,hquart,hc,hg,hstar,hH,hp,_⟩ := hv
  have hS := scale_real_pos
  have hd' : 0 < (v.d:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hd,by unfold val Params.r; positivity,?_,by unfold val; positivity,?_,
    by unfold val; positivity,?_,?_,?_,star_bound hg hstar,center_bound hd hH,
    by unfold val; positivity,?_,?_,?_,success_bound hd hp⟩
  · have h := Nat.cast_lt (α := ℝ) |>.mpr hr'
    push_cast at h
    unfold val
    field_simp
    linarith only [h]
  · have h := Nat.cast_le (α := ℝ) |>.mpr hs'
    push_cast [Nat.cast_sub (show 1 ≤ v.d by omega)] at h
    unfold val
    field_simp
    linarith only [h]
  · have h := Nat.cast_le (α := ℝ) |>.mpr hq'
    push_cast at h
    unfold val
    field_simp
    linarith only [h]
  · have h := Nat.cast_le (α := ℝ) |>.mpr hM
    push_cast at h
    unfold val
    field_simp
    linarith only [h]
  · have h := Nat.cast_le (α := ℝ) |>.mpr hc
    push_cast at h
    unfold val
    field_simp
    linarith only [h]
  · have h := Nat.cast_le (α := ℝ) |>.mpr hl
    push_cast at h
    unfold val
    field_simp
    linarith only [h]
  · have h := Nat.cast_le (α := ℝ) |>.mpr hu
    push_cast at h
    unfold val
    field_simp
    linarith only [h]
  · have h := Nat.cast_le (α := ℝ) |>.mpr hquart
    push_cast [Nat.cast_sub (show 6 ≤ 3*(v.d-1) by omega)] at h
    unfold val
    field_simp
    linarith only [h]

end BorsukParity.Adaptive
