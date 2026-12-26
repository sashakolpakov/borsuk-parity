module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The seven phase cells. In a triangle of the phase lattice we
choose a vertex whose barycentric coordinate is largest. The third
bound in the cell is responsible for the radius 5/3 near the centroid. -/

namespace BorsukParity.Phase

private def inside (x y : ℝ) := |x| ≤ 5/3 ∧ |y| ≤ 5/3 ∧ |x-y| ≤ 5/3

private theorem triangle {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ 1) :
    ∃ i j : ℤ, inside ((u-i)+3*(v-j)) (3*(u-i)+2*(v-j)) := by
  by_cases h₀ : u ≤ 1-u-v ∧ v ≤ 1-u-v
  · refine ⟨0,0,?_⟩
    simp only [inside,abs_le,Int.cast_zero]
    constructor <;> (repeat' constructor) <;> linarith only [hu,hv,h,h₀.1,h₀.2]
  rcases le_total v u with huv | huv
  · have h₁ : 1-u-v ≤ u := le_of_not_ge fun he => h₀ ⟨he,huv.trans he⟩
    refine ⟨1,0,?_⟩
    simp only [inside,abs_le,Int.cast_zero,Int.cast_one]
    constructor <;> (repeat' constructor) <;> linarith only [hu,hv,h,huv,h₁]
  · have h₁ : 1-u-v ≤ v := le_of_not_ge fun he => h₀ ⟨huv.trans he,he⟩
    refine ⟨0,1,?_⟩
    simp only [inside,abs_le,Int.cast_zero,Int.cast_one]
    constructor <;> (repeat' constructor) <;> linarith only [hu,hv,h,huv,h₁]

private theorem tile {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ∃ i j : ℤ, inside ((u-i)+3*(v-j)) (3*(u-i)+2*(v-j)) := by
  rcases le_total (u+v) 1 with h|h
  · exact triangle hu hv h
  obtain ⟨i,j,hij⟩ := triangle (sub_nonneg.mpr hu') (sub_nonneg.mpr hv') (by linarith)
  refine ⟨1-i,1-j,?_⟩
  have he (z : ℝ) (k : ℤ) : z - ((1-k:ℤ):ℝ) = -(1-z-k) := by push_cast; ring
  rw [he,he,mul_neg,mul_neg,mul_neg,← neg_add,← neg_add]
  have hneg (x y : ℝ) (hxy : inside x y) : inside (-x) (-y) := by
    rw [inside,abs_neg,abs_neg,show -x - -y = -(x-y) by ring,abs_neg]
    exact hxy
  exact hneg _ _ hij

private theorem periods (n k : ℤ) :
    ∃ (j : Fin 7) (p q : ℤ), (n:ℝ)+3*k = (j.val:ℝ)+7*p ∧
      3*(n:ℝ)+2*k = 3*(j.val:ℝ)+7*q := by
  let j : Fin 7 := ⟨((n+3*k)%7).toNat,by omega⟩
  let p := (n+3*k)/7
  have h : n+3*k = (j.val:ℤ)+7*p := by unfold j p; simp only; omega
  refine ⟨j,p,3*p-k,?_,?_⟩
  · exact_mod_cast h
  · exact_mod_cast (show 3*n+2*k = 3*(j.val:ℤ)+7*(3*p-k) by omega)

/-- Every phase pair has a common label modulo seven. -/
theorem lattice (α β : ℝ) :
    ∃ (j : Fin 7) (p q : ℤ) (x y : ℝ),
      α = (j.val:ℝ) + x + 7*p ∧ β = 3*(j.val:ℝ) + y + 7*q ∧
      |x| ≤ 5/3 ∧ |y| ≤ 5/3 ∧ |x-y| ≤ 5/3 := by
  let a := (3*β-2*α)/7
  let b := (3*α-β)/7
  obtain ⟨i,l,h⟩ := tile (Int.fract_nonneg a) (Int.fract_lt_one a).le
    (Int.fract_nonneg b) (Int.fract_lt_one b).le
  obtain ⟨j,p,q,h₁,h₂⟩ := periods (⌊a⌋+i) (⌊b⌋+l)
  refine ⟨j,p,q,_,_,?_,?_,h⟩
  · push_cast at h₁
    unfold Int.fract a b at *
    linarith only [h₁]
  · push_cast at h₂
    unfold Int.fract a b at *
    linarith only [h₂]

end BorsukParity.Phase
