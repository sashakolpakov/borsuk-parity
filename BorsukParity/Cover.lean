module

public import BorsukParity.Cap
public import BorsukParity.Labels
public import BorsukFormal.Orthants

@[expose] public section

/-! A cover by arbitrary labelled regions gives a closed cone cover after
taking all nonnegative multiples, adjoining zero and taking closures. -/

open Set BorsukFormal
open scoped RealInnerProductSpace

namespace BorsukParity

variable {n : ℕ}

def rays (C : Set (Space n)) : Set (Space n) :=
  {x | x = 0 ∨ ∃ t : ℝ, 0 ≤ t ∧ ∃ u ∈ C, x = t • u}

theorem rays_smul {C : Set (Space n)} {x : Space n} (hx : x ∈ rays C)
    {t : ℝ} (ht : 0 ≤ t) : t • x ∈ rays C := by
  rcases hx with rfl | ⟨a, ha, u, hu, rfl⟩
  · exact Or.inl (smul_zero _)
  · exact Or.inr ⟨t * a, mul_nonneg ht ha, u, hu, (mul_smul t a u).symm⟩

theorem rays_inner {C : Set (Space n)}
    (hC : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪x, y⟫)
    {x y : Space n} (hx : x ∈ rays C) (hy : y ∈ rays C) : 0 ≤ ⟪x, y⟫ := by
  rcases hx with rfl | ⟨a, ha, u, hu, rfl⟩
  · simp
  rcases hy with rfl | ⟨b, hb, v, hv, rfl⟩
  · simp
  rw [real_inner_smul_left, real_inner_smul_right]
  exact mul_nonneg ha (mul_nonneg hb (hC u hu v hv))

theorem close_regions {ι : Type} [Fintype ι] {N : ℕ}
    (card : Fintype.card ι = N) (C : ι → Set (Space n))
    (acute : ∀ j, ∀ x ∈ C j, ∀ y ∈ C j, 0 ≤ ⟪x, y⟫)
    (cover : ∀ x, ∃ j, x ∈ C j) : Nonempty (AcuteConeCover (Space n) N) := by
  classical
  let e : Fin N ≃ ι := Fintype.equivOfCardEq (by simp [card])
  refine ⟨⟨fun i => closure (rays (C (e i))), fun _ => isClosed_closure, ?_, ?_, ?_, ?_⟩⟩
  · exact fun _ => subset_closure (Or.inl rfl)
  · intro i t ht x hx
    have cont : Continuous (fun z : Space n => t • z) := continuous_const_smul t
    exact closure_minimal
      (s := rays (C (e i))) (t := (fun z : Space n => t • z) ⁻¹' closure (rays (C (e i))))
      (fun _ hz => subset_closure (rays_smul hz ht)) (isClosed_closure.preimage cont) hx
  · intro i x hx y hy
    have left : ∀ v ∈ rays (C (e i)), 0 ≤ ⟪x, v⟫ := by
      intro v hv
      have H : IsClosed {u : Space n | 0 ≤ ⟪u, v⟫} :=
        isClosed_le continuous_const (continuous_id.inner continuous_const)
      exact closure_minimal (fun u hu => rays_inner (acute (e i)) hu hv) H hx
    have H : IsClosed {v : Space n | 0 ≤ ⟪x, v⟫} :=
      isClosed_le continuous_const (continuous_const.inner continuous_id)
    exact closure_minimal (fun v hv => left v hv) H hy
  · intro x
    obtain ⟨j, hj⟩ := cover x
    refine ⟨e.symm j, ?_⟩
    simp only [e.apply_symm_apply]
    exact subset_closure (Or.inr ⟨1, zero_le_one, x, hj, (one_smul ℝ x).symm⟩)

abbrev Region (k : ℕ) := (Fin k → Bool) ⊕ (Fin (k+1) × Bool)

def region {k : ℕ} : Region k → Set (Space (k+1))
  | .inl t => {x | Fits (label t) (fun i => x i) ∧ ∀ i b, ¬ Cap i b (fun j => x j)}
  | .inr (i, b) => {x | Cap i b (fun j => x j)}

theorem cover_parity {k : ℕ} (h : 6 ≤ k) :
    Nonempty (AcuteConeCover (Space (k+1)) (2^k + 2*(k+1))) := by
  classical
  refine close_regions (ι := Region k) ?_ region ?_ ?_
  · simp [Region, Nat.mul_comm]
  · intro j x hx y hy
    rw [space_inner_eq_sum]
    rcases j with t | ⟨i, b⟩
    · exact fits_dot (s := label t) (x := fun i => x i) (y := fun i => y i)
        hx.1 hy.1 (outside (by omega) _ hx.2) (outside (by omega) _ hy.2)
    · exact cap_dot (i := i) (b := b) (x := fun j => x j) (y := fun j => y j) hx hy
  · intro x
    by_cases H : ∃ i b, Cap i b (fun j => x j)
    · obtain ⟨i, b, hb⟩ := H
      exact ⟨.inr (i,b), hb⟩
    · obtain ⟨t, ht⟩ := label_cover (fun j => x j)
      exact ⟨.inl t, ht, fun i b hb => H ⟨i,b,hb⟩⟩

end BorsukParity
