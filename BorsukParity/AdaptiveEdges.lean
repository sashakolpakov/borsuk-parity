module

public import BorsukParity.AdaptiveLine

@[expose] public section

/-! Local tests for consecutive vertices. The forward half of a cell
uses the right node's tangent. The reflected half uses the left node's. -/

namespace BorsukParity.Adaptive

def Params.edge (v : Params) (a b : Node) : Prop :=
  let y := 2*v.M-a.x
  let z := 2*v.M-b.x
  a.x < b.x ∧ b.x ≤ v.M ∧ b.w ≤ a.w ∧
  a.lroot^2 ≤ v.R*a.x ∧ b.lroot^2 ≤ v.R*b.x ∧
  a.rroot^2 ≤ v.R*y ∧ b.rroot^2 ≤ v.R*z ∧
  b.lr^2*(v.q^2+b.x^2) ≤ scale^2*v.q^2 ∧
  a.rr^2*(v.q^2+y^2) ≤ scale^2*v.q^2 ∧
  v.vertex b.x b.lr b.lk a.x a.lroot a.w 0 ∧
  v.vertex b.x b.lr b.lk b.x b.lroot b.w 0 ∧
  v.vertex y a.rr a.rk y a.rroot 0 a.w ∧
  v.vertex y a.rr a.rk z b.rroot 0 b.w

instance (v : Params) (a b : Node) : Decidable (v.edge a b) := by
  unfold Params.edge
  dsimp only
  infer_instance

def Params.check (v : Params) (a : Node) : List Node → Bool
  | [] => a.x == v.M
  | b::bs => decide (v.edge a b) && v.check b bs

def Params.certified (v : Params) (a : Node) (bs : List Node) : Bool :=
  decide v.valid && (a.x == 0) && v.check a bs

end BorsukParity.Adaptive
