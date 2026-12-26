module

public import BorsukParity.SphereBands
public import BorsukParity.SupportDifference
public import BorsukParity.LatitudeSlope

@[expose] public section

/-! The energy split between adjacent layers. At correlation c a lift
inserts the factor c into the scalar correlation. Taking the slope at
one gives a second linear equation for the two energies. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace BorsukParity.Spherical

open SphereLaw
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m k : ℕ} {x : Space E ℝ} {u v : Space E E}

private theorem lift_correlation (hd : Module.finrank ℝ E = m) (hm : 13 ≤ m)
    (hx : x ∈ Degree.layer power k) (hu : u ∈ Degree.layer power (k+1))
    (hv : v ∈ Degree.layer power (k-1)) (he : lift E x = u + v)
    (c : ℝ) (hc : c ∈ Ioo (0:ℝ) 1) :
    latitudeEigen m (-c) (k+1)*‖u‖^2 + latitudeEigen m (-c) (k-1)*‖v‖^2 =
      c * latitudeEigen m (-c) k * ‖x‖^2 := by
  obtain ⟨π,_,hf,hs,hM,hangle,_⟩ := support_difference hd hm (Ioo_subset_Icc_self hc)
  have hsnd : MeasurePreserving Prod.snd π uniform := hf.comp hs
  have hcross : ⟪lift E x,average E hf hs (lift E x)⟫_ℝ =
      c * ⟪x,average ℝ hf hs x⟫_ℝ := by
    rw [average_inner,average_inner,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hf.quasiMeasurePreserving.ae (lift_ae x),
      hsnd.quasiMeasurePreserving.ae (lift_ae x),hangle] with z h₁ h₂ h₃
    rw [h₁,h₂,real_inner_smul_left,real_inner_smul_right,h₃,Real.inner_apply]
    ring
  have hm' : 13 ≤ (m:ℝ) := by exact_mod_cast hm
  have hc' : -c ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hc.2],by linarith [hc.1]⟩
  have hU := Degree.eigen power (average_symm (G := E) hf hs)
    (triangular hf hs hm' hc' hM) _ hu
  have hV := Degree.eigen power (average_symm (G := E) hf hs)
    (triangular hf hs hm' hc' hM) _ hv
  have hX := Degree.eigen power (average_symm (G := ℝ) hf hs)
    (triangular hf hs hm' hc' hM) _ hx
  have hvu := Degree.layer_ortho power (by omega : k-1 < k+1) hv hu
  have huv := (real_inner_comm _ _).trans hvu
  rw [he,map_add,hU,hV,hX] at hcross
  simp only [inner_add_left,inner_add_right,real_inner_smul_right,hvu,huv,
    real_inner_self_eq_norm_sq,mul_zero,zero_add,add_zero] at hcross
  rw [mul_assoc c]
  exact hcross

private theorem weight_equation {d U V N : ℝ} (hd : 13 ≤ d) (hs : U + V = N)
    (h : ∀ c ∈ Ioo (0:ℝ) 1,
      latitudeEigen d (-c) (k+1)*U + latitudeEigen d (-c) (k-1)*V =
        c * latitudeEigen d (-c) k * N) :
    latRate d (k+1)*U + latRate d (k-1)*V = (1 + latRate d k)*N := by
  have hc : Tendsto (fun c : ℝ => c) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl := ((latSlope_tendsto hd (k+1)).mul_const U).add
    ((latSlope_tendsto hd (k-1)).mul_const V)
  have hr := ((hc.mul (latSlope_tendsto hd k)).const_add 1).mul_const N
  rw [one_mul] at hr
  refine tendsto_nhds_unique (hl.congr' ?_) hr
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc'
  have he := h c hc'
  have hp : 0 < 1-c := sub_pos.mpr hc'.2
  simp only [latSlope]
  field_simp
  rw [← hs] at he ⊢
  linarith only [he]

private theorem solve_weights {d U V N : ℝ} (hd : 13 ≤ d) (hk : k ≠ 0) (hs : U + V = N)
    (he : latRate d (k+1)*U + latRate d (k-1)*V = (1 + latRate d k)*N) :
    U = ((k:ℝ)+d-2)/(2*(k:ℝ)+d-2)*N ∧ V = (k:ℝ)/(2*(k:ℝ)+d-2)*N := by
  have hp : 0 < d-1 := by linarith
  have hq : 0 < 2*(k:ℝ)+d-2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold latRate at he
  rw [Nat.cast_sub (by omega : 1 ≤ k)] at he
  push_cast at he
  field_simp at he
  rw [← hs] at he ⊢
  constructor <;> rw [div_mul_eq_mul_div,eq_div_iff hq.ne'] <;> linarith only [he]

/-- The upper and lower projections of the lift carry complementary
fractions of the scalar energy. For constants all the energy goes up. -/
theorem lift_weights (hd : Module.finrank ℝ E = m) (hm : 13 ≤ m)
    (hx : x ∈ Degree.layer power k) :
    ‖band (k+1) (lift E x)‖^2 = ((k:ℝ)+m-2)/(2*(k:ℝ)+m-2)*‖x‖^2 ∧
    (k ≠ 0 → ‖band (k-1) (lift E x)‖^2 = (k:ℝ)/(2*(k:ℝ)+m-2)*‖x‖^2) := by
  have hm' : 13 ≤ (m:ℝ) := by exact_mod_cast hm
  have he := lift_split hx
  by_cases hk : k = 0
  · subst k
    rw [ite_eq_left rfl,add_zero] at he
    have hp : (m:ℝ)-2 ≠ 0 := by linarith
    refine ⟨?_,fun h => (h rfl).elim⟩
    rw [← he,lift_norm,Nat.cast_zero,mul_zero,zero_add,div_self hp,one_mul]
  rw [ite_eq_right hk] at he
  have hu := band_mem (k+1) (lift E x)
  have hv := band_mem (k-1) (lift E x)
  have hs : ‖band (k+1) (lift E x)‖^2 + ‖band (k-1) (lift E x)‖^2 = ‖x‖^2 := by
    have hn := congrArg (fun z => ‖z‖^2) he
    have ho := Degree.layer_ortho power (by omega : k-1 < k+1) hv hu
    rw [lift_norm,norm_add_sq_real,real_inner_comm,ho] at hn
    linarith
  have h := solve_weights hm' hk hs (weight_equation hm' hs (lift_correlation hd hm hx hu hv he))
  exact ⟨h.1,fun _ => h.2⟩

end
end BorsukParity.Spherical
