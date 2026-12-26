module

public import BorsukParity.Polars
public import BorsukParity.Balanced

@[expose] public section

/-! The triangular mesh certificate of §§11–12. The two entries of the scan
are the smallest vertex seen so far and the smallest feasible sum seen
so far. Only the running minimum and the reflected index are needed.
Cellwise affine lower bounds then give a certificate on the full triangle. -/

open MeasureTheory Set

namespace BorsukParity

variable {n i j : ℕ} {z : ℕ → ℝ} {s K : ℝ} {Z : ℝ → ℝ}

/-- Prefix minima, indexed from zero. -/
noncomputable def meshPrefix (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => z 0
  | i+1 => min (meshPrefix z i) (z (i+1))

/-- The two running minima in the final loop of mesh_bound. The starting
candidate before reading the first reflected vertex is twice z₀. -/
noncomputable def meshScan (z : ℕ → ℝ) (n : ℕ) : ℕ → ℝ × ℝ
  | 0 => (z 0, min (2*z 0) (z 0 + z n))
  | i+1 =>
    let state := meshScan z n i
    let p := min state.1 (z (i+1))
    (p, min state.2 (p + z (n-(i+1))))

theorem meshPrefix_le (z : ℕ → ℝ) (hi : i ≤ j) : meshPrefix z j ≤ z i := by
  induction j with
  | zero => simp [show i = 0 by omega, meshPrefix]
  | succ j ih =>
    rw [meshPrefix]
    rcases eq_or_lt_of_le hi with he | h
    · exact (min_le_right _ _).trans_eq (congrArg z he.symm)
    · exact (min_le_left _ _).trans (ih (by omega))

private theorem meshPrefix_attained (z : ℕ → ℝ) (i : ℕ) :
    ∃ j ≤ i, meshPrefix z i = z j := by
  induction i with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ i ih =>
    rw [meshPrefix]
    rcases le_total (meshPrefix z i) (z (i+1)) with h | h
    · obtain ⟨j,hj,he⟩ := ih
      exact ⟨j,by omega,(min_eq_left h).trans he⟩
    · exact ⟨_,le_rfl,min_eq_right h⟩

theorem meshScan_prefix (z : ℕ → ℝ) (n i : ℕ) :
    (meshScan z n i).1 = meshPrefix z i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [meshScan,meshPrefix,ih]

theorem meshScan_le (z : ℕ → ℝ) (n : ℕ) (hi : i ≤ j) :
    (meshScan z n j).2 ≤ meshPrefix z i + z (n-i) := by
  induction j with
  | zero =>
    rw [show i = 0 by omega, meshScan,meshPrefix,Nat.sub_zero]
    exact min_le_right _ _
  | succ j ih =>
    simp only [meshScan,meshScan_prefix]
    rcases eq_or_lt_of_le hi with rfl | h
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih (by omega))

private theorem meshScan_attained (z : ℕ → ℝ) {k : ℕ} (hk : k ≤ n) :
    ∃ i j, i+j ≤ n ∧ (meshScan z n k).2 = z i + z j := by
  induction k with
  | zero =>
    rcases le_total (2*z 0) (z 0 + z n) with h | h
    · exact ⟨0,0,by omega,(min_eq_left h).trans (two_mul _)⟩
    · exact ⟨0,n,by omega,min_eq_right h⟩
  | succ k ih =>
    have he : (meshScan z n (k+1)).2 =
        min (meshScan z n k).2 (meshPrefix z (k+1) + z (n-(k+1))) := by
      simp only [meshScan,meshScan_prefix,meshPrefix]
    rw [he]
    rcases le_total (meshScan z n k).2 (meshPrefix z (k+1) + z (n-(k+1))) with h | h
    · rw [min_eq_left h]
      exact ih (by omega)
    · obtain ⟨i,hi,hi'⟩ := meshPrefix_attained z (k+1)
      exact ⟨i,n-(k+1),by omega,(min_eq_right h).trans (by rw [hi'])⟩

/-- A linear list of inequalities suffices for every pair of vertices. -/
theorem mesh_vertex_of_prefix
    (h : ∀ i ≤ n, K ≤ meshPrefix z i + z (n-i))
    (hij : i+j ≤ n) : K ≤ z i + z j := by
  have hh := h (n-j) (Nat.sub_le _ _)
  rw [show n-(n-j) = j by omega] at hh
  exact hh.trans (add_le_add (meshPrefix_le z (by omega : i ≤ n-j)) le_rfl)

/-- The linear scan returns the exact minimum of the triangular array. -/
theorem meshScan_minimum (z : ℕ → ℝ) (n : ℕ) :
    IsLeast {v | ∃ i j, i+j ≤ n ∧ v = z i + z j} (meshScan z n n).2 := by
  refine ⟨meshScan_attained z le_rfl,?_⟩
  rintro _ ⟨i,j,hij,rfl⟩
  exact mesh_vertex_of_prefix (fun _ h => meshScan_le z n h) hij

/-- Adjacent values need only interpolate a lower bound. They need not
be the actual endpoint values of Z. -/
def MeshInterpolation (Z : ℝ → ℝ) (z : ℕ → ℝ) (n : ℕ) (s : ℝ) : Prop :=
  ∀ i < n, ∀ a ∈ Icc (0:ℝ) 1,
    (1-a)*z i + a*z (i+1) ≤ Z (((i:ℝ)+a)*s)

private theorem mesh_cell (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ (n:ℝ)) :
    ∃ i < n, ∃ a ∈ Icc (0:ℝ) 1, x = (i:ℝ)+a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction k with
  | zero =>
    exact ⟨0,by omega,x,⟨hx,by simpa using hx'⟩,by simp⟩
  | succ k ih =>
    by_cases h : x ≤ ((k+1:ℕ):ℝ)
    · obtain ⟨i,hi,a,ha,he⟩ := ih h
      exact ⟨i,by omega,a,ha,he⟩
    · refine ⟨k+1,by omega,x-((k+1:ℕ):ℝ),⟨by linarith,?_⟩,by ring⟩
      rw [Nat.cast_succ] at hx'
      linarith

private theorem mesh_local {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (ht : (i:ℝ) + a + ((j:ℝ) + b) ≤ (n:ℝ))
    (hv : ∀ i j : ℕ, i+j ≤ n → K ≤ z i + z j) :
    K ≤ ((1-a)*z i + a*z (i+1)) + ((1-b)*z j + b*z (j+1)) := by
  have hij : i+j ≤ n := by
    exact_mod_cast (show (i:ℝ)+j ≤ n by linarith [ha.1,hb.1])
  have h00 := hv i j hij
  by_cases he : i+j = n
  · have he' : (i:ℝ)+j = n := by exact_mod_cast he
    rw [show a = 0 by linarith [ha.1,hb.1],show b = 0 by linarith [ha.1,hb.1]]
    simpa using h00
  have h10 := hv (i+1) j (by omega)
  have h01 := hv i (j+1) (by omega)
  by_cases h : a+b ≤ 1
  · linarith only [mul_le_mul_of_nonneg_left h00 (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left h10 ha.1,mul_le_mul_of_nonneg_left h01 hb.1]
  · have hk : i+j+1 < n := by
      exact_mod_cast (show (i:ℝ)+j+1 < n by linarith)
    have h11 := hv (i+1) (j+1) (by omega)
    linarith only [mul_le_mul_of_nonneg_left h11 (sub_nonneg.mpr (le_of_not_ge h)),
      mul_le_mul_of_nonneg_left h10 (sub_nonneg.mpr hb.2),
      mul_le_mul_of_nonneg_left h01 (sub_nonneg.mpr ha.2)]

/-- Each intersected cell splits along its descending diagonal. The
upper half occurs only when all four vertices are feasible. -/
theorem mesh_triangle_of_vertices (hn : 0 < n) (hs : 0 < s)
    (hi : MeshInterpolation Z z n s)
    (hv : ∀ i j : ℕ, i+j ≤ n → K ≤ z i + z j)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : x+y ≤ (n:ℝ)*s) :
    K/2 ≤ (Z x + Z y)/2 := by
  obtain ⟨i,hi',a,ha,he⟩ := mesh_cell hn (div_nonneg hx hs.le) ((div_le_iff₀ hs).mpr (by linarith))
  obtain ⟨j,hj,b,hb,hf⟩ := mesh_cell hn (div_nonneg hy hs.le) ((div_le_iff₀ hs).mpr (by linarith))
  have ht' : (i:ℝ)+a+((j:ℝ)+b) ≤ n := by
    rw [← he,← hf,← add_div]
    exact (div_le_iff₀ hs).mpr ht
  rw [(div_eq_iff hs.ne').mp he,(div_eq_iff hs.ne').mp hf]
  exact div_le_div_of_nonneg_right ((mesh_local ha hb ht' hv).trans
    (add_le_add (hi _ hi' a ha) (hi _ hj b hb))) (by norm_num)

/-- The triangular lower bound directly in terms of the two running minima. -/
theorem mesh_triangle (hn : 0 < n) (hs : 0 < s) (hi : MeshInterpolation Z z n s)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : x+y ≤ (n:ℝ)*s) :
    (meshScan z n n).2 / 2 ≤ (Z x + Z y)/2 :=
  mesh_triangle_of_vertices hn hs hi
    (fun _ _ hij => mesh_vertex_of_prefix (fun _ h => meshScan_le z n h) hij) hx hy ht

/-- The negative height penalty is an infimum of affine functions.
This handles the endpoint x = 0 where a minimizing height may not exist. -/
private theorem penalty_concave {A x y a : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : a ∈ Icc (0:ℝ) 1) :
    (1-a)*(-(max (Real.sqrt A - Real.sqrt x) 0)^2) +
      a*(-(max (Real.sqrt A - Real.sqrt y) 0)^2) ≤
      -(max (Real.sqrt A - Real.sqrt ((1-a)*x+a*y)) 0)^2 := by
  have ha' := sub_nonneg.mpr ha.2
  apply (polar_height_inf hA (add_nonneg (mul_nonneg ha' hx) (mul_nonneg ha.1 hy))).2
  rintro _ ⟨w, hw, rfl⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left (polar_height_loss hA hx hw.1 hw.2) ha')
    (mul_le_mul_of_nonneg_left (polar_height_loss hA hy hw.1 hw.2) ha.1)).trans ?_
  exact le_of_eq (by ring)

variable {m c t H α R M β B : ℝ} {F f : ℝ → ℝ}

/-- After replacing the cap by any affine function, the full objective
including both penalties is concave on the nonnegative half line. -/
theorem polarZ_affine_concave (hm : 0 ≤ m) (hc : 0 ≤ c) (hα : 0 ≤ α) (hR : 0 ≤ R)
    (t H b p : ℝ) {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a ∈ Icc (0:ℝ) 1) :
    let Z := polarZ (fun r => b + p*r) m c t H α R
    (1-a)*Z x + a*Z y ≤ Z ((1-a)*x + a*y) := by
  have hl := penalty_concave (mul_nonneg (mul_nonneg zero_le_two hc) hα)
    (mul_nonneg hR hx) (mul_nonneg hR hy) ha
  rw [show (1-a)*(R*x)+a*(R*y) = R*((1-a)*x+a*y) by ring] at hl
  have hq : ((1-a)*x+a*y-H)^2 ≤ (1-a)*(x-H)^2+a*(y-H)^2 := by
    linarith only [mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr ha.2)) (sq_nonneg (x-y))]
  dsimp only [polarZ]
  linarith only [hl,mul_le_mul_of_nonneg_left hq (mul_nonneg hα hm)]

/-- On each cell choose a lower affine function for F, for instance its
right tangent. Both tabulated values must be valid for this same line.
A shared vertex must therefore pass the checks from both sides. -/
def PolarMesh (F : ℝ → ℝ) (m c t H α R : ℝ) (z : ℕ → ℝ) (n : ℕ) (s : ℝ) : Prop :=
  ∀ i < n, ∃ b p : ℝ,
    (∀ x ∈ Icc ((i:ℝ)*s) (((i+1:ℕ):ℝ)*s), b+p*x ≤ F x) ∧
    z i ≤ polarZ (fun r => b+p*r) m c t H α R ((i:ℝ)*s) ∧
    z (i+1) ≤ polarZ (fun r => b+p*r) m c t H α R (((i+1:ℕ):ℝ)*s)

theorem PolarMesh.interpolation (h : PolarMesh F m c t H α R z n s)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (hα : 0 ≤ α) (hR : 0 ≤ R) (hs : 0 ≤ s) :
    MeshInterpolation (polarZ F m c t H α R) z n s := by
  intro i hi a ha
  obtain ⟨b,p,hF,hx,hy⟩ := h i hi
  have h1 := add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha.2))
    (mul_le_mul_of_nonneg_left hy ha.1)
  have h2 := polarZ_affine_concave hm hc hα hR t H b p
    (show 0 ≤ (i:ℝ)*s by positivity) (show 0 ≤ ((i+1:ℕ):ℝ)*s by positivity) ha
  apply (h1.trans h2).trans
  rw [show (1-a)*((i:ℝ)*s)+a*(((i+1:ℕ):ℝ)*s) = ((i:ℝ)+a)*s by rw [Nat.cast_succ]; ring]
  have hh : ((i:ℝ)+a)*s ∈ Icc ((i:ℝ)*s) (((i+1:ℕ):ℝ)*s) := by
    rw [Nat.cast_succ]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith [ha.1]) hs,
      mul_le_mul_of_nonneg_right (by linarith [ha.2]) hs⟩
  unfold polarZ
  linarith only [hF _ hh]

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Feed the scan result into the two-pole estimate. The mesh values use
the units of polarF, so the tail f(2M) is added after rescaling. -/
theorem polar_pair_mesh (A : PolarSupport μ m c t M β) (A' : PolarSupport ν m c t M β)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (ht : 0 ≤ t) (hα : 0 ≤ α) (hR : 0 ≤ R)
    (hB : 0 < B)
    (hi : Integrable (fun u => f (A.h u)) μ)
    (hi' : Integrable (fun u => f (A'.h u)) ν)
    (hw : (∫ u, A.h u / (1 - A.ω u) ∂μ) + (∫ u, A'.h u / (1 - A'.ω u) ∂ν) ≤ 2 * H)
    (hn : 0 < n) (hs : 0 < s) (hspan : (n:ℝ)*s = 2*M)
    (hz : PolarMesh (polarF f M B) m c t H α R z n s) :
    f (2*M) + 2 * (α*(β+t*H^2) + (meshScan z n n).2/2) / B ≤
      (∫ u, f (A.h u) ∂μ)/2 + (∫ u, f (A'.h u) ∂ν)/2 := by
  apply polar_pair_probability A A' hm hc ht hα hR hB hi hi' hw
  intro x y hx hy hxy
  exact add_le_add le_rfl (mesh_triangle hn hs (hz.interpolation hm hc hα hR hs.le)
    hx hy (hxy.trans_eq hspan.symm))

private theorem cap_right_bound {d K x b : ℝ} (hd : 2 ≤ d) (hK : 0 ≤ K)
    (hx : 0 ≤ x) (hb : x ≤ b) :
    balancedCap d K b + (b-x) * (K * (1+b^2)^(-d/2)) ≤ balancedCap d K x := by
  rcases eq_or_lt_of_le hb with rfl | h
  · simp
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (balancedCap d K)
    (fun u => -(K * (1 + u ^ 2) ^ (-d / 2))) h
    (fun x _ => (balancedCap_deriv hd K x).continuousAt.continuousWithinAt)
    (fun u _ => balancedCap_deriv hd K u)
  have hpow : (1+b^2)^(-d/2) ≤ (1+u^2)^(-d/2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (add_le_add le_rfl (pow_le_pow_left₀ (hx.trans hu.1.le) hu.2.le 2)) (by linarith)
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  linarith only [he,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hK)
    (sub_nonneg.mpr h.le)]

/-- The positive magnitude of the scaled cap derivative. -/
noncomputable def meshSlope (d q b : ℝ) := (1 + (b/q)^2)^(-d/2) / q

/-- The cap with the upper tail removed, in the units used by the mesh. -/
noncomputable def meshCap (d q M B : ℝ) :=
  polarF (fun x => balancedCap d (2/B) (x/q)) M B

/-- Right tangent bound for the scaled cap. -/
theorem polarF_right_tangent {d q x b : ℝ} (hd : 2 ≤ d) (hq : 0 < q)
    (hB : 0 < B) (M : ℝ) (hx : 0 ≤ x) (hb : x ≤ b) :
    meshCap d q M B b + (b-x) * meshSlope d q b ≤ meshCap d q M B x := by
  have h := cap_right_bound hd (show 0 ≤ 2/B by positivity) (div_nonneg hx hq.le)
    (div_le_div_of_nonneg_right hb hq.le)
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ B/2 by positivity)
  unfold meshCap polarF meshSlope
  field_simp at h' ⊢
  linarith only [h']

/-- Numerical certificates may round the accumulated integral and the
positive slope down independently. Each endpoint check uses the line
from the right end of the current cell. -/
theorem polarMesh_of_right_bounds {d q : ℝ} (hd : 2 ≤ d) (hq : 0 < q)
    (hB : 0 < B) (hs : 0 ≤ s)
    (hv : ∀ i < n, ∃ v g : ℝ,
      v ≤ meshCap d q M B (((i+1:ℕ):ℝ)*s) ∧ g ≤ meshSlope d q (((i+1:ℕ):ℝ)*s) ∧
      z i ≤ polarZ (fun _ => v+s*g) m c t H α R ((i:ℝ)*s) ∧
      z (i+1) ≤ polarZ (fun _ => v) m c t H α R (((i+1:ℕ):ℝ)*s)) :
    PolarMesh (meshCap d q M B) m c t H α R z n s := by
  intro i hi
  obtain ⟨v,g,hv,hg,h₀,h₁⟩ := hv i hi
  let b := ((i+1:ℕ):ℝ)*s
  refine ⟨v+b*g,-g,?_,?_,?_⟩
  · intro x hx
    have h := polarF_right_tangent hd hq hB M
      (show 0 ≤ x from le_trans (by positivity) hx.1) hx.2
    have hg' := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hx.2)
    unfold b
    linarith only [h,hv,hg']
  · apply h₀.trans
    unfold polarZ b
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)
  · apply h₁.trans
    unfold polarZ b
    exact le_of_eq (by ring)

end BorsukParity
