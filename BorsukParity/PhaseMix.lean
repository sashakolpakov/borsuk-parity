module

public import BorsukParity.PhaseBasis

@[expose] public section

/-! In the rank-six problem, the two omitted forms can be chosen
so that the first has scores 1, 0 and −1 in the initial basis. When
the second couples the middle ray to an extreme ray, mix these two
vectors with opposite phases. The new rays have equal first scores
and distinct second scores. -/

open scoped InnerProductSpace ComplexConjugate

namespace BorsukParity.ProjectorModel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : V → E}

omit [FiniteDimensional ℂ V] in
private theorem repr_mass (b : OrthonormalBasis (Fin 3) ℂ V) {x : V} (hx : ‖x‖ = 1) :
    ‖b.repr x 0‖^2 + ‖b.repr x 1‖^2 + ‖b.repr x 2‖^2 = 1 := by
  rw [← Fin.sum_univ_three (fun i => ‖b.repr x i‖^2),← EuclideanSpace.norm_sq_eq,
    b.repr.norm_map,hx,one_pow]

omit [FiniteDimensional ℂ V] in
theorem axis_projector (h : ProjectorModel p) (b : OrthonormalBasis (Fin 3) ℂ V)
    {x : V} (hx : ‖x‖ = 1) {i : Fin 3} (hmiss : ∀ j, j ≠ i → b.repr x j = 0) :
    p x = p (b i) := by
  have hh := EuclideanSpace.norm_sq_eq (b.repr x)
  rw [b.repr.norm_map,hx,one_pow,Finset.sum_eq_single i
    (fun j _ hj => by simp [hmiss j hj]) (fun hi => (hi (Finset.mem_univ _)).elim),
    OrthonormalBasis.repr_apply_apply] at hh
  apply Eq.symm
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [h.dist_sq (b.orthonormal.1 _) hx,← hh,sub_self,mul_zero]

omit [FiniteDimensional ℂ V] in
/-- In three coordinates, disjoint supports force one ray onto an axis. -/
theorem disjoint_axis (h : ProjectorModel p) (b : OrthonormalBasis (Fin 3) ℂ V)
    {W : Submodule ℝ E}
    (hs : ∀ i, ∀ x : V, ‖x‖ = 1 → b.repr x i = 0 → p (b i) - p x ∉ W) :
    ∀ x : V, ‖x‖ = 1 → ∀ y : V, ‖y‖ = 1 → p x - p y ∈ W →
      (∀ i, b.repr x i = 0 ∨ b.repr y i = 0) → False := by
  have two (x y : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : p x - p y ∈ W)
      (hm : ∀ i, b.repr x i = 0 ∨ b.repr y i = 0)
      ⦃j k⦄ (hj : b.repr x j = 0) (hk : b.repr x k = 0) (hne : j ≠ k) : False := by
    obtain ⟨i,hi⟩ := (show ∀ j k : Fin 3, j ≠ k → ∃ i, ∀ l, l ≠ i → l = j ∨ l = k
      by decide) j k hne
    have hz (l) (hl : l ≠ i) : b.repr x l = 0 := by
      rcases hi l hl with rfl | rfl
      · exact hj
      · exact hk
    have hn : b.repr x i ≠ 0 := by
      intro he
      have hzero : b.repr x = 0 := by
        apply PiLp.ext
        intro l
        rcases eq_or_ne l i with rfl | hne
        · exact he
        · exact hz l hne
      have := b.repr.norm_map x
      simp [hzero,hx] at this
    rw [h.axis_projector b hx hz] at hw
    exact hs i y hy ((hm i).resolve_left hn) hw
  intro x hx y hy hw hm
  have tx := two x y hx hy hw hm
  have ty := two y x hy hx (by rw [← neg_sub]; exact W.neg_mem hw) (fun i => (hm i).symm)
  rcases hm 0 with x₀ | y₀ <;> rcases hm 1 with x₁ | y₁
  · exact tx x₀ x₁ (by decide)
  · rcases hm 2 with x₂ | y₂
    · exact tx x₀ x₂ (by decide)
    · exact ty y₁ y₂ (by decide)
  · rcases hm 2 with x₂ | y₂
    · exact tx x₁ x₂ (by decide)
    · exact ty y₀ y₂ (by decide)
  · exact ty y₀ y₁ (by decide)

private theorem phase_choice {s : ℂ} (hs : s ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z * conj s + conj z * s ≠ 0 := by
  by_cases ht : conj s + s = 0
  · refine ⟨Complex.I,Complex.norm_I,?_⟩
    rw [Complex.conj_I,neg_mul,← sub_eq_add_neg,← mul_sub]
    apply mul_ne_zero Complex.I_ne_zero
    intro he
    rw [sub_eq_zero.mp he,← two_mul] at ht
    exact (mul_ne_zero (by norm_num) hs) ht
  · exact ⟨1,norm_one,by simpa using ht⟩

private noncomputable def τ : ℂ := (Real.sqrt 2 : ℂ)⁻¹

private theorem τ_ne : τ ≠ 0 := by
  unfold τ
  exact inv_ne_zero (by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0))

omit [FiniteDimensional ℂ V] in
private theorem mixed_norm {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u,v⟫_ℂ = 0) : ‖τ • (u + v)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v huv
  rw [hu,hv] at hh
  rw [norm_smul,mul_pow,sq ‖u+v‖,hh,τ,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt (by norm_num)]
  norm_num

private theorem mix_vectors (b : OrthonormalBasis (Fin 3) ℂ V)
    (hd : Module.finrank ℂ V = 3) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ c : OrthonormalBasis (Fin 3) ℂ V,
      c 0 = τ • (b 0 + z • b 1) ∧ c 1 = τ • (b 0 - z • b 1) ∧ c 2 = b 2 := by
  let u := b 0
  let v := z • b 1
  let w := b 2
  have hu : ‖u‖ = 1 := b.orthonormal.1 _
  have hv : ‖v‖ = 1 := by rw [show v = z • b 1 from rfl,norm_smul,hz,b.orthonormal.1 _,one_mul]
  have hw : ‖w‖ = 1 := b.orthonormal.1 _
  have huv : ⟪u,v⟫_ℂ = 0 := by
    unfold u v
    rw [inner_smul_right,b.orthonormal.inner_eq_zero (by decide),mul_zero]
  have huw : ⟪u,w⟫_ℂ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have hvw : ⟪v,w⟫_ℂ = 0 := by
    unfold v w
    rw [inner_smul_left,b.orthonormal.inner_eq_zero (by decide),mul_zero]
  have hp := mixed_norm hu hv huv
  have hm : ‖τ • (u-v)‖ = 1 := by
    rw [sub_eq_add_neg]
    exact mixed_norm hu (by rwa [norm_neg]) (by rw [inner_neg_right,huv,neg_zero])
  have hpm : ⟪τ • (u+v),τ • (u-v)⟫_ℂ = 0 := by
    rw [inner_smul_left,inner_smul_right,inner_add_left,inner_sub_right,inner_sub_right,
      huv,inner_eq_zero_symm.mp huv,inner_self_eq_one_of_norm_eq_one hu,
      inner_self_eq_one_of_norm_eq_one hv]
    ring
  have hpw : ⟪τ • (u+v),w⟫_ℂ = 0 := by rw [inner_smul_left,inner_add_left,huw,hvw]; ring
  have hmw : ⟪τ • (u-v),w⟫_ℂ = 0 := by rw [inner_smul_left,inner_sub_left,huw,hvw]; ring
  let f : Fin 3 → V := ![τ • (u+v),τ • (u-v),w]
  have ho : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,-smul_add,hp,hm,hw,hpm,hpw,hmw,inner_eq_zero_symm.mp hpm,
        inner_eq_zero_symm.mp hpw,inner_eq_zero_symm.mp hmw]
  have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank' (by rw [hd,Fintype.card_fin])
  exact ⟨OrthonormalBasis.mk ho hs.ge,by simp [f,u,v],by simp [f,u,v],by simp [f,w]⟩

omit [FiniteDimensional ℂ V] in
private theorem mixed_distinct (b c : OrthonormalBasis (Fin 3) ℂ V)
    {B : E} {T : V →ₗ[ℂ] V} (hs : T.IsSymmetric)
    (he : ∀ x, ‖x‖ = 1 → ⟪T x,x⟫_ℂ = (⟪B,p x⟫_ℝ : ℂ))
    {z : ℂ} (hz : z * conj ⟪T (b 1),b 0⟫_ℂ + conj z * ⟪T (b 1),b 0⟫_ℂ ≠ 0)
    (hc₀ : c 0 = τ • (b 0 + z • b 1)) (hc₁ : c 1 = τ • (b 0 - z • b 1)) :
    ⟪B,p (c 0)⟫_ℝ ≠ ⟪B,p (c 1)⟫_ℝ := by
  intro h
  have h' := (he _ (c.orthonormal.1 0)).trans
    ((congrArg Complex.ofReal h).trans (he _ (c.orthonormal.1 1)).symm)
  rw [hc₀,hc₁,map_smul,map_smul,inner_smul_left,inner_smul_left,inner_smul_right,
    inner_smul_right] at h'
  have hp : conj τ ≠ 0 := by simpa using τ_ne
  have hd := mul_left_cancel₀ τ_ne (mul_left_cancel₀ hp h')
  have hsym : ⟪T (b 0),b 1⟫_ℂ = conj ⟪T (b 1),b 0⟫_ℂ := by
    rw [inner_conj_symm,hs _ _]
  simp only [map_add,map_sub,map_smul,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,inner_smul_left,inner_smul_right,hsym] at hd
  apply hz
  linear_combination hd/2

omit [FiniteDimensional ℂ V] in
private theorem mixed_score (h : ProjectorModel p) (b c : OrthonormalBasis (Fin 3) ℂ V)
    {z : ℂ} (hz : ‖z‖ = 1)
    (hc₀ : c 0 = τ • (b 0 + z • b 1)) (hc₁ : c 1 = τ • (b 0 - z • b 1))
    (hc₂ : c 2 = b 2) {x : V} (hx : ‖x‖ = 1)
    (hmiss : c.repr x 0 = 0 ∨ c.repr x 1 = 0) :
    2 * ⟪p (b 0)-p (b 2),p x⟫_ℝ = 1 - 3*‖c.repr x 2‖^2 := by
  have hp : conj τ ≠ 0 := by simpa using τ_ne
  have he : ‖⟪b 0,x⟫_ℂ‖ = ‖⟪b 1,x⟫_ℂ‖ := by
    rcases hmiss with h₀ | h₁
    · rw [c.repr_apply_apply,hc₀,inner_smul_left,inner_add_left,inner_smul_left] at h₀
      rw [eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h₀).resolve_left hp),
        norm_neg,norm_mul,Complex.norm_conj,hz,one_mul]
    · rw [c.repr_apply_apply,hc₁,inner_smul_left,inner_sub_left,inner_smul_left] at h₁
      rw [sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hp),
        norm_mul,Complex.norm_conj,hz,one_mul]
  have hr := repr_mass b hx
  simp only [OrthonormalBasis.repr_apply_apply,he] at hr
  rw [inner_sub_left,h.gram _ (b.orthonormal.1 _) _ hx,h.gram _ (b.orthonormal.1 _) _ hx,
    he,c.repr_apply_apply,hc₂]
  linarith only [hr]

private theorem mix_basis_left (h : ProjectorModel p) (b : OrthonormalBasis (Fin 3) ℂ V)
    {W : Submodule ℝ E} (ha : p (b 0) - p (b 2) ∈ Wᗮ)
    {B : E} (hb : B ∈ Wᗮ) {T : V →ₗ[ℂ] V} (hs : T.IsSymmetric)
    (he : ∀ x, ‖x‖ = 1 → ⟪T x,x⟫_ℂ = (⟪B,p x⟫_ℝ : ℂ))
    (hm : ⟪T (b 1),b 0⟫_ℂ ≠ 0) :
    ∃ c : OrthonormalBasis (Fin 3) ℂ V, ∀ x : V, ‖x‖ = 1 → ∀ y : V, ‖y‖ = 1 →
      p x - p y ∈ W → (∀ i, c.repr x i = 0 ∨ c.repr y i = 0) → False := by
  obtain ⟨z,hz,hz'⟩ := phase_choice hm
  obtain ⟨c,h₀,h₁,h₂⟩ := mix_vectors b h.dim hz
  have hd := mixed_distinct b c hs he hz' h₀ h₁
  have hscore (x : V) (hx : ‖x‖ = 1) := h.mixed_score b c hz h₀ h₁ h₂ hx
  have hzero (i j : Fin 3) (hi : i ≠ j) : c.repr (c i) j = 0 := by
    rw [c.repr_apply_apply,c.orthonormal.inner_eq_zero hi.symm]
  refine ⟨c,h.disjoint_axis c ?_⟩
  intro i x hx hm hW
  have hA := Submodule.inner_left_of_mem_orthogonal hW ha
  have hB := Submodule.inner_left_of_mem_orthogonal hW hb
  rw [inner_sub_right,sub_eq_zero] at hA hB
  have hxy (hi : i = 0 ∨ i = 1) : c.repr x 2 = 0 := by
    have hi' : c.repr (c i) 0 = 0 ∨ c.repr (c i) 1 = 0 := by
      rcases hi with rfl|rfl
      · exact Or.inr (hzero _ _ (by decide))
      · exact Or.inl (hzero _ _ (by decide))
    have hx' : c.repr x 0 = 0 ∨ c.repr x 1 = 0 := by
      rcases hi with rfl|rfl
      · exact Or.inl hm
      · exact Or.inr hm
    have e₁ := hscore (c i) (c.orthonormal.1 i) hi'
    have e₂ := hscore x hx hx'
    rw [hzero i 2 (by omega),norm_zero,hA] at e₁
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [e₁,e₂]))
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · have hw := hxy (Or.inl rfl)
    rw [h.axis_projector c hx (i := 1) (by
      intro j hj
      rcases (show j = 0 ∨ j = 2 by omega) with rfl|rfl
      · exact hm
      · exact hw)] at hB
    exact hd hB
  · have hw := hxy (Or.inr rfl)
    rw [h.axis_projector c hx (i := 0) (by
      intro j hj
      rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
      · exact hm
      · exact hw)] at hB
    exact hd hB.symm
  · rw [c.repr_apply_apply,h₂] at hm
    rw [h₂,inner_sub_left,inner_sub_left,h.gram _ (b.orthonormal.1 0) _ (b.orthonormal.1 2),
      h.gram _ (b.orthonormal.1 2) _ (b.orthonormal.1 2),
      h.gram _ (b.orthonormal.1 0) _ hx,h.gram _ (b.orthonormal.1 2) _ hx,
      b.orthonormal.inner_eq_zero (by decide),inner_self_eq_one_of_norm_eq_one (b.orthonormal.1 2),
      hm,norm_zero,norm_one] at hA
    linarith [sq_nonneg ‖⟪b 0,x⟫_ℂ‖]

/-- An adjacent coupling allows an equal mixture with distinct second
scores. Interchanging the extreme axes handles the other coupling. -/
theorem mix_basis (h : ProjectorModel p) (b : OrthonormalBasis (Fin 3) ℂ V)
    {W : Submodule ℝ E} (ha : p (b 0) - p (b 2) ∈ Wᗮ)
    {B : E} (hb : B ∈ Wᗮ) {T : V →ₗ[ℂ] V} (hs : T.IsSymmetric)
    (he : ∀ x, ‖x‖ = 1 → ⟪T x,x⟫_ℂ = (⟪B,p x⟫_ℝ : ℂ))
    (hm : ⟪T (b 1),b 0⟫_ℂ ≠ 0 ∨ ⟪T (b 1),b 2⟫_ℂ ≠ 0) :
    ∃ c : OrthonormalBasis (Fin 3) ℂ V, ∀ x : V, ‖x‖ = 1 → ∀ y : V, ‖y‖ = 1 →
      p x - p y ∈ W → (∀ i, c.repr x i = 0 ∨ c.repr y i = 0) → False := by
  rcases hm with hm|hm
  · exact h.mix_basis_left b ha hb hs he hm
  · let c := b.reindex (Equiv.swap 0 2)
    have h₀ : c 0 = b 2 := by simp [c,OrthonormalBasis.reindex_apply]
    have h₁ : c 1 = b 1 := by simp [c,OrthonormalBasis.reindex_apply,Equiv.swap_apply_def]
    have h₂ : c 2 = b 0 := by simp [c,OrthonormalBasis.reindex_apply]
    refine h.mix_basis_left c ?_ hb hs he ?_
    · rw [h₀,h₂,← neg_sub]
      exact Wᗮ.neg_mem ha
    · rwa [h₁,h₀]

end BorsukParity.ProjectorModel
