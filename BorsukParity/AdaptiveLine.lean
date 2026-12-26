module

public import BorsukParity.AdaptiveData
public import BorsukParity.AdaptiveTangent
public import BorsukParity.Polars

@[expose] public section

/-! Real and integer forms of the vertex test on the adaptive mesh.
The slack terms wL and wR allow a lower bound at one vertex to
compensate for a smaller value at its reflected vertex. -/

namespace BorsukParity.Adaptive

open TrialData.CapArithmetic

/-- The objective with the cap replaced by its certified affine lower bound. -/
noncomputable def Params.line (v : Params) (b r k : ℕ) (x : ℝ) : ℝ :=
  val v.A * (val v.c - (val v.q)^2 + (val v.q)^2 * (val v.cs - val v.c) +
    val v.t * (val v.H)^2) +
    polarZ (tangent v.d scale v.q b r k) (↑(v.d-1):ℝ)
      (val v.c) (val v.t) (val v.H) (val v.A) (val v.R) x

/-- Clear all denominators and separate the two signs before evaluating
the inequality with natural numbers. -/
def Params.vertex (v : Params) (b r k x root wL wR : ℕ) : Prop :=
  let pos := v.A*scale^2*v.c + v.A*v.q^2*v.cs + v.R*x*scale^2 + 2*v.A*v.t*v.H*x
  let neg := v.A*(v.d-1)*((x-v.H)+(v.H-x))^2*scale + v.R*v.H*scale^2 +
    v.A*v.q^2*(scale+v.c) + v.A*v.t*v.H^2 + (v.B-root)^2*scale^2
  let num := r^v.d*((b-x)*Q+b*factor r scale k (v.d-2))
  let den := v.q*scale^v.d*Q
  ((v.T+wL)*scale^3+neg)*den ≤ num*scale^4+(pos+wR*scale^3)*den

instance (v : Params) (b r k x root wL wR : ℕ) :
    Decidable (v.vertex b r k x root wL wR) := by
  unfold Params.vertex
  dsimp only
  infer_instance

end BorsukParity.Adaptive
