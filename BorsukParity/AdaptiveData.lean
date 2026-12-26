module

public import BorsukParity.CapArithmetic

@[expose] public section

/-! Natural number witnesses for the nonuniform subdivision of the polar triangle.
The radius is in trillionths, the probability in units of 10⁻⁵⁰. All
other lengths, angles (cosines) and multipliers use a common denominator. -/

namespace BorsukParity.Adaptive
open TrialData.CapArithmetic

def scale : ℕ := 10^24

noncomputable def val (x : ℕ) : ℝ := (x:ℝ)/scale

theorem scale_pos : 0 < scale := by unfold scale; positivity
theorem val_nonneg (x : ℕ) : 0 ≤ val x := by unfold val; positivity
theorem val_mono {x y : ℕ} (h : x ≤ y) : val x ≤ val y :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

def rho : ℕ → ℕ
  | 0 => p*scale/(2*10^45)+1
  | 1 => 4*10^20*scale/314159265358979323846 + 1
  | n+2 => rho n * ((n+2)^2-1)/(n+2)^2 + 1

structure Params where
  d : ℕ
  radius : ℕ
  success : ℕ
  s : ℕ
  q : ℕ
  t : ℕ
  c : ℕ
  cs : ℕ
  g : ℕ
  H : ℕ
  M : ℕ
  A : ℕ
  R : ℕ
  T : ℕ
  B : ℕ

def Params.r (v : Params) : ℕ := v.radius*10^12

def root2 : ℕ := 1414213562373095048801688

def Params.valid (v : Params) : Prop :=
  let m := v.d-1
  14 ≤ v.d ∧ 0 < v.radius ∧ (scale+2*v.r)^2 < 2*scale^2 ∧
  0 < v.s ∧ m*scale^2 ≤ 2*v.d*v.s^2 ∧ 0 < v.q ∧ v.q^2+(v.r+v.s)^2 ≤ scale^2 ∧
  scale+2*v.r ≤ 2*v.M ∧ 0 < v.t ∧ scale^2 ≤ 3*v.t^2 ∧ 5*v.t^2 ≤ 2*scale^2 ∧
  4*v.t^4+(3*m-6)*v.t^2*scale^2 ≤ m*scale^4 ∧
  2*v.c*scale+(scale+2*v.r)^2 ≤ 2*scale^2 ∧
  (2*scale+2*v.t)*scale ≤ v.g^2 ∧
  2*v.cs*scale^3+(scale^2+v.g*v.r)^2 ≤ 2*scale^4 ∧
  scale*root2+2*rho (v.d-2)*v.r ≤ 2*v.H*root2 ∧
  v.success*Q*scale ≤ v.T*normal (v.d-2)*10^50 ∧ 2*v.c*v.A ≤ v.B^2

instance (v : Params) : Decidable v.valid := by unfold Params.valid; dsimp only; infer_instance

structure Node where
  x : ℕ
  w : ℕ
  lroot : ℕ
  rroot : ℕ
  lr : ℕ
  lk : ℕ
  rr : ℕ
  rk : ℕ

end BorsukParity.Adaptive
