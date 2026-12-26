module

public import BorsukParity.ProjectorGeometry
public import BorsukParity.SICLines

@[expose] public section

/-! The Hesse configuration in the column model. We use the conjugate
phase in the vector so that its scalar product with x contains the
ordinary phase. This convention also fixes the slopes of the zero lines. -/

open scoped InnerProductSpace ComplexConjugate

namespace BorsukParity.SIC
noncomputable section

def root : ℂ := ⟨-1/2, Real.sqrt 3/2⟩

private theorem root_eq : 1 + root + root^2 = 0 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  apply Complex.ext <;>
    simp only [pow_two,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.one_re,Complex.one_im,Complex.zero_re,Complex.zero_im,root] <;> nlinarith

private theorem root_cube : root^3 = 1 := by
  linear_combination (root-1) * root_eq

private theorem root_ne : root ≠ 1 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [root] at hr

private theorem root_norm : ‖root‖ = 1 := by
  have h := congrArg norm root_cube
  rw [norm_pow,norm_one] at h
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (3:ℕ) ≠ 0)).mp
    (h.trans (one_pow _).symm)

def phase (j : Fin 3) := root^j.val

private theorem phase_norm (j : Fin 3) : ‖phase j‖ = 1 := by
  rw [phase,norm_pow,root_norm,one_pow]

private theorem phase_add (i j : Fin 3) : phase (i+j) = phase i * phase j := by
  unfold phase
  rw [← pow_add, ← Nat.mod_add_div (i.val+j.val) 3, pow_add,pow_mul,root_cube,one_pow,mul_one]
  rfl

private theorem phase_eq_one {i : Fin 3} (h : phase i = 1) : i = 0 := by
  fin_cases i
  · rfl
  · exact (root_ne (by simpa [phase] using h)).elim
  · change root^2 = 1 at h
    have he := root_cube
    rw [pow_succ, h, one_mul] at he
    exact (root_ne he).elim

private theorem phase_diff (i j : Fin 3) : phase i * conj (phase j) = phase (i-j) := by
  rw [← sub_add_cancel i j,phase_add,mul_assoc,Complex.mul_conj',phase_norm,sub_add_cancel]
  simp

private theorem phase_injective : Function.Injective phase := by
  intro i j h
  apply sub_eq_zero.mp
  apply phase_eq_one
  rw [← phase_diff,h,Complex.mul_conj',phase_norm]
  simp

private theorem phase_sum {i : Fin 3} (hi : i ≠ 0) : ‖1 + phase i‖ = 1 := by
  fin_cases i
  · exact (hi rfl).elim
  · change ‖1 + root^1‖ = 1
    rw [pow_one,show 1+root = -root^2 by linear_combination root_eq,norm_neg,norm_pow,
      root_norm,one_pow]
  · change ‖1 + root^2‖ = 1
    rw [show 1+root^2 = -root by linear_combination root_eq,norm_neg,root_norm]

def ray (a b : Fin 3) : ProjectorModel.Columns.Vector :=
  WithLp.toLp 2 (![![0,1,-conj (phase b)], ![-conj (phase b),0,1], ![1,-conj (phase b),0]] a)

private theorem ray_zero (a b : Fin 3) : ray a b a = 0 := by fin_cases a <;> rfl
private theorem ray_one (a b : Fin 3) : ray a b (a+1) = 1 := by fin_cases a <;> rfl
private theorem ray_two (a b : Fin 3) : ray a b (a+2) = -conj (phase b) := by fin_cases a <;> rfl

private theorem ray_inner (a b : Fin 3) (x : ProjectorModel.Columns.Vector) :
    ⟪ray a b,x⟫_ℂ = x (a+1) - phase b * x (a+2) := by
  have he (f : Fin 3 → ℂ) : ∑ k, f k = f a + f (a+1) + f (a+2) := by
    rw [Fin.sum_univ_three]
    fin_cases a
    · rfl
    · change f 0 + f 1 + f 2 = f 1 + f 2 + f 0
      ring
    · change f 0 + f 1 + f 2 = f 2 + f 0 + f 1
      ring
  simp only [PiLp.inner_apply,he,RCLike.inner_apply',ray_zero,ray_one,ray_two,
    map_zero,map_one,map_neg,starRingEnd_self_apply,zero_mul,one_mul,zero_add,neg_mul,
    sub_eq_add_neg]

/-- The nine normalized Hesse reference vectors. -/
def ref (i : I) : ProjectorModel.Columns.Vector :=
  ((Real.sqrt 2 : ℂ)⁻¹) • ray i.1 i.2

private theorem ref_inner (a b c d : Fin 3) :
    ⟪ref (a,b),ref (c,d)⟫_ℂ =
      (ray c d (a+1) - phase b * ray c d (a+2))/2 := by
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp only [ref,inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,
    ray_inner,← mul_assoc,← sq,inv_pow,hs,div_eq_inv_mul]

theorem ref_unit (i : I) : ‖ref i‖ = 1 := by
  obtain ⟨a,b⟩ := i
  have h := ref_inner a b a b
  rw [ray_one,ray_two,mul_neg,Complex.mul_conj',phase_norm] at h
  have he : ⟪ref (a,b),ref (a,b)⟫_ℂ = 1 := by rw [h]; norm_num
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),he]
  simp

private theorem ray_difference (a b c d : Fin 3) (hij : (a,b) ≠ (c,d)) :
    ‖ray c d (a+1) - phase b * ray c d (a+2)‖ = 1 := by
  rcases (show ∀ a c : Fin 3, a = c ∨ a = c+1 ∨ a = c+2 by decide) a c with h | h | h
  · subst a
    have hbd : b ≠ d := fun h => hij (by rw [h])
    rw [ray_one,ray_two,mul_neg,sub_neg_eq_add,phase_diff]
    exact phase_sum (sub_ne_zero.mpr hbd)
  · rw [h,(show ∀ c : Fin 3, c+1+1 = c+2 by decide) c,(show ∀ c : Fin 3, c+1+2 = c by decide) c,
      ray_two,ray_zero,mul_zero,sub_zero,norm_neg,Complex.norm_conj,phase_norm]
  · rw [h,(show ∀ c : Fin 3, c+2+1 = c by decide) c,(show ∀ c : Fin 3, c+2+2 = c+1 by decide) c,
      ray_zero,ray_one,mul_one,zero_sub,norm_neg,phase_norm]

theorem ref_overlap {i j : I} (hij : i ≠ j) : ‖⟪ref i,ref j⟫_ℂ‖^2 = 1/4 := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  rw [ref_inner,norm_div,ray_difference a b c d hij]
  norm_num

variable {x : ProjectorModel.Columns.Vector}

private theorem zero_equation {a b : Fin 3} (h : ‖⟪ref (a,b),x⟫_ℂ‖^2 = 0) :
    x (a+1) = phase b * x (a+2) := by
  have hh := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  rw [ref,inner_smul_left,ray_inner] at hh
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by simp [hn]))

private theorem unit_ne (hx : ‖x‖ = 1) (a : Fin 3) (h₁ : x (a+1) = 0)
    (h₂ : x (a+2) = 0) : x a ≠ 0 := by
  intro h₀
  have hh : x = 0 := by
    apply PiLp.ext
    intro k
    change x k = 0
    rcases (show ∀ i j : Fin 3, i = j ∨ i = j+1 ∨ i = j+2 by decide) k a with h | h | h
    · exact h ▸ h₀
    · exact h ▸ h₁
    · exact h ▸ h₂
  simp [hh] at hx

/-- Two vanishing coordinates in the same group force a coordinate ray. -/
private theorem repeat_group (hx : ‖x‖ = 1) {a b c : Fin 3} (hbc : b ≠ c)
    (h : x (a+1) = phase b * x (a+2)) (h' : x (a+1) = phase c * x (a+2))
    {k j : Fin 3} (hk : x (k+1) = phase j * x (k+2)) : k = a := by
  have h₂ : x (a+2) = 0 := by
    by_contra hn
    exact hbc (phase_injective (mul_right_cancel₀ hn (h.symm.trans h')))
  have h₁ : x (a+1) = 0 := by rw [h,h₂,mul_zero]
  have hn := unit_ne hx a h₁ h₂
  rcases (show ∀ i j : Fin 3, i = j ∨ i = j+1 ∨ i = j+2 by decide) k a with hh | hh | hh
  · exact hh
  · rw [hh,(show ∀ a : Fin 3, a+1+1 = a+2 by decide) a,
      (show ∀ a : Fin 3, a+1+2 = a by decide) a,h₂] at hk
    have hp : phase j ≠ 0 := norm_ne_zero_iff.mp ((phase_norm j).trans_ne one_ne_zero)
    exact (mul_ne_zero hp hn hk.symm).elim
  · rw [hh,(show ∀ a : Fin 3, a+2+1 = a by decide) a,
      (show ∀ a : Fin 3, a+2+2 = a+1 by decide) a,h₁,mul_zero] at hk
    exact (hn hk).elim

/-- One vanishing coordinate in each group closes the cycle of three
coordinate ratios. Their product is one. -/
private theorem phase_cycle (hx : ‖x‖ = 1) {b c d : Fin 3}
    (hb : x 1 = phase b * x 2) (hc : x 2 = phase c * x 0)
    (hd : x 0 = phase d * x 1) : b+c+d = 0 := by
  have hn : x 0 ≠ 0 := by
    intro hz
    have h₂ : x 2 = 0 := by rw [hc,hz,mul_zero]
    exact unit_ne hx 0 (show x 1 = 0 by rw [hb,h₂,mul_zero]) h₂ hz
  apply phase_eq_one
  apply mul_right_cancel₀ hn
  rw [phase_add,phase_add,one_mul]
  calc
    _ = phase d * (phase b * (phase c * x 0)) := by ring
    _ = x 0 := by rw [← hc,← hb,← hd]

/-- Any three Hesse references orthogonal to one ray form an affine line.
No condition on the remaining six overlaps is needed. -/
theorem zeros (hx : ‖x‖ = 1) (Z : Finset I) (hc : Z.card = 3)
    (hz : ∀ i ∈ Z, ‖⟪ref i,x⟫_ℂ‖^2 = 0) :
    ∃ m k, Z = line m k := by
  have he (a b : Fin 3) (h : (a,b) ∈ Z) : x (a+1) = phase b * x (a+2) :=
    zero_equation (hz _ h)
  by_cases hd : ∃ a b c : Fin 3, (a,b) ∈ Z ∧ (a,c) ∈ Z ∧ b ≠ c
  · obtain ⟨a,b,c,hb,hc',hbc⟩ := hd
    refine ⟨none,a,Finset.eq_of_subset_of_card_le ?_ (by rw [line_card,hc])⟩
    rintro ⟨k,j⟩ hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,repeat_group hx hbc
      (he a b hb) (he a c hc') (he k j hk)⟩
  have hi : Set.InjOn Prod.fst (Z : Set I) := by
    rintro ⟨a,b⟩ hb ⟨k,c⟩ hc' h
    change a = k at h
    subst k
    exact Prod.ext rfl (by_contra fun hbc => hd ⟨a,b,c,hb,hc',hbc⟩)
  have hall : Z.image Prod.fst = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_iff.mpr hi,hc,Finset.card_univ,Fintype.card_fin]
  have hit (a : Fin 3) : ∃ b, (a,b) ∈ Z := by
    obtain ⟨⟨k,b⟩,hb,hk⟩ := Finset.mem_image.mp (show a ∈ Z.image Prod.fst by simp [hall])
    change k = a at hk
    exact ⟨b,hk ▸ hb⟩
  obtain ⟨b,hb⟩ := hit 0
  obtain ⟨c,hc'⟩ := hit 1
  obtain ⟨d,hd'⟩ := hit 2
  have hsum := phase_cycle hx (he _ _ hb) (he _ _ hc') (he _ _ hd')
  have h₀ := (show ∀ b c : Fin 3, b+(c-b)*0 = b by decide) b c
  have h₁ := (show ∀ b c : Fin 3, b+(c-b)*1 = c by decide) b c
  have h₂ := (show ∀ b c d : Fin 3, b+c+d = 0 → b+(c-b)*2 = d by decide) b c d hsum
  refine ⟨some (c-b),b,Eq.symm (Finset.eq_of_subset_of_card_le ?_ (by rw [line_card,hc]))⟩
  rintro ⟨k,j⟩ hj
  have hj' : j = b + (c-b)*k := (Finset.mem_filter.mp hj).2
  subst j
  fin_cases k
  · exact h₀.symm ▸ hb
  · exact h₁.symm ▸ hc'
  · exact h₂.symm ▸ hd'

end
end BorsukParity.SIC
