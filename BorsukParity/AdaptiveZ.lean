module

public import BorsukParity.AdaptiveData
public import BorsukParity.Balanced
public import BorsukParity.Polars

@[expose] public section

namespace BorsukParity.Adaptive

/-- One side of the polar objective in the unnormalized cap units of
the adaptive certificate. The constant includes the contribution of
the support-point bound and the common height allowance. -/
noncomputable def Params.Z (v : Params) (x : ℝ) :=
  val v.A * (val v.c - (val v.q)^2 + (val v.q)^2 * (val v.cs - val v.c) +
    val v.t * (val v.H)^2) +
    polarZ (fun z => balancedCap v.d 1 (z/val v.q)) (↑(v.d-1):ℝ)
      (val v.c) (val v.t) (val v.H) (val v.A) (val v.R) x

end BorsukParity.Adaptive
