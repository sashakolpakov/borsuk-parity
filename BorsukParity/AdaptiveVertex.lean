module

public import BorsukParity.AdaptiveLine

@[expose] public section

/-! The integer vertex test implies a lower bound for the real
objective. The two square roots are rounded in opposite directions,
increasing the subtracted penalty. -/

namespace BorsukParity.Adaptive

open TrialData.CapArithmetic

private theorem clear_vertex (S T wL wR pos neg num den : ℕ) (hs : 0 < S) (hd : 0 < den)
    (h : ((T+wL)*S^3+neg)*den ≤ num*S^4+(pos+wR*S^3)*den) :
    (T:ℝ)/S + (wL:ℝ)/S ≤ (num:ℝ)/den + ((pos:ℝ)-neg)/(S:ℝ)^4 + (wR:ℝ)/S := by
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h'
  field_simp
  linarith only [h']

private theorem difference_sq (x y : ℕ) :
    (((x-y:ℕ):ℝ) + ((y-x:ℕ):ℝ))^2 = ((x:ℝ)-y)^2 := by
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_add,Nat.cast_sub h,← neg_sub,neg_sq]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,add_zero,Nat.cast_sub h]

private theorem penalty_bound {v : Params} {x root : ℕ}
    (hB : 2*v.c*v.A ≤ v.B^2) (hr : root^2 ≤ v.R*x) :
    (max (Real.sqrt (2*val v.c*val v.A) - Real.sqrt (val v.R*val x)) 0)^2 ≤
      (val (v.B-root))^2 := by
  have hs := scale_pos
  have h₁ : Real.sqrt (2*val v.c*val v.A) ≤ val v.B := by
    refine Real.sqrt_le_iff.mpr ⟨val_nonneg _,?_⟩
    unfold val
    field_simp
    exact_mod_cast hB
  have h₂ : val root ≤ Real.sqrt (val v.R*val x) := by
    apply Real.le_sqrt_of_sq_le
    unfold val
    field_simp
    exact_mod_cast hr
  apply pow_le_pow_left₀ (le_max_right _ _)
  refine max_le ((sub_le_sub h₁ h₂).trans ?_) (val_nonneg _)
  have h := val_mono (show v.B ≤ v.B-root+root by omega)
  rw [sub_le_iff_le_add]
  simpa only [val,Nat.cast_add,add_div] using h

/-- A successful integer check pays for the chosen slack at this vertex.
No relation between the two rounded square roots is required. -/
theorem vertex_bound {v : Params} {b r k x root wL wR : ℕ} (hq : 0 < v.q)
    (hB : 2*v.c*v.A ≤ v.B^2) (hx : x ≤ b) (hr : root^2 ≤ v.R*x)
    (h : v.vertex b r k x root wL wR) :
    val v.T + val wL ≤ v.line b r k (val x) + val wR := by
  let pos := v.A*scale^2*v.c + v.A*v.q^2*v.cs + v.R*x*scale^2 + 2*v.A*v.t*v.H*x
  let neg := v.A*(v.d-1)*((x-v.H)+(v.H-x))^2*scale + v.R*v.H*scale^2 +
    v.A*v.q^2*(scale+v.c) + v.A*v.t*v.H^2 + (v.B-root)^2*scale^2
  let num := r^v.d*((b-x)*Q+b*factor r scale k (v.d-2))
  let den := v.q*scale^v.d*Q
  have hs := scale_pos
  have hQ : 0 < Q := Nat.cast_pos.mp Q_pos
  have hden : 0 < den := by unfold den; positivity
  have ht : val v.T + val wL ≤
      (num:ℝ)/den + ((pos:ℝ)-neg)/(scale:ℝ)^4 + val wR :=
    clear_vertex scale v.T wL wR pos neg num den hs hden h
  have he : ((pos:ℝ)-neg)/(scale:ℝ)^4 =
      val v.A * (val v.c - (val v.q)^2 + (val v.q)^2 * (val v.cs - val v.c) +
        val v.t * (val v.H)^2) - val v.A * (↑(v.d-1):ℝ) * (val x - val v.H)^2 +
      (val v.R + 2 * val v.A * val v.t * val v.H) * (val x - val v.H) -
        (val (v.B-root))^2 := by
    unfold pos neg val
    push_cast
    rw [difference_sq x v.H]
    field_simp
    ring
  have hn : tangent v.d scale v.q b r k (val x) = (num:ℝ)/den :=
    tangent_value v.d scale v.q b r k x hs hq hx
  rw [he] at ht
  rw [Params.line,polarZ,hn]
  linarith only [ht,penalty_bound hB hr]

end BorsukParity.Adaptive
