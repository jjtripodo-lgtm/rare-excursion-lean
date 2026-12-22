module

public import RareStationaryHeavyArray
public import RareCriticalStationaryBlock

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators
noncomputable section
namespace RareStationaryCharacteristicProduct
open RareRawStationaryBlock RareBlockCharacteristic ExcursionPerpetuityAtRoot
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

-- Bounded elaboration budget for the critical original-word array.
set_option maxHeartbeats 600000 in
theorem stationary_critical_product
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hi : iIndepFun A μ) (hne : ¬ A 0 =ᵐ[μ] fun _ => (1:ℝ))
    {q H : ℝ} (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (hIA : ∀ n, Integrable (A n) μ)
    (hkI : Integrable (fun w => (A 0 w)^(2:ℝ)) μ) (hroot : (∫ w, (A 0 w)^(2:ℝ) ∂μ)=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂μ,
      0 < A 0 w → Real.log (A 0 w) ∈ AddSubgroup.zmultiples b))
    (hm : Integrable (fun w => (A 0 w)^(2:ℝ)*Real.log (A 0 w)) μ)
    (u h : J → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H)
    (n : ℝ → ℕ) {τ : ℝ}
    (hT : Tendsto (fun a => (n a:ℝ)*RareCriticalInnovation.ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ)) :
    let c := (1-q)/q
    let X := fun w => perpetuity A w-1
    let Δ := ∫ w, ExcursionIncrement.inc 2 (X w) ∂μ
    let M := ∫ w, (A 0 w)^(2:ℝ)*Real.log (A 0 w) ∂μ
    let B := RareBlockBudgets.block
    Tendsto (fun a : ℝ => (∫ w, osc u h (a*block c 0 (B a) (fun j => A j w)) ∂μ)^(n a/B a))
      (𝓝[>] (0:ℝ))
      (𝓝 (Complex.exp (τ • (((c^(2:ℝ)*Δ^2)/(2*M)) • test₂ u h 0)))) := by
  dsimp only
  let B := RareBlockBudgets.block
  let c := (1-q)/q
  let X := fun w => perpetuity A w-1
  let Δ := ∫ w, ExcursionIncrement.inc 2 (X w) ∂μ
  let M := ∫ w, (A 0 w)^(2:ℝ)*Real.log (A 0 w) ∂μ
  let C : ℂ := ((c^(2:ℝ)*Δ^2)/(2*M)) • test₂ u h 0
  let U (a : ℝ) := ∫ w, test u h (a*block c 0 (B a) (fun j => A j w)) ∂μ
  let V (a : ℝ) := ((RareCriticalInnovation.ρ a)⁻¹ • U a)/(B a:ℂ)
  let D (a : ℝ) := (B a:ℝ)*RareCriticalInnovation.ρ a
  let N (a : ℝ) := n a/B a
  have hB := RareHeavyActualDeletion.manuscript_depth_diverges.eventually (eventually_gt_atTop 0)
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0<a := self_mem_nhdsWithin
  have hlog : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 1≤RareBlockBudgets.ℓ a :=
    RareBlockBudgets.log_tends.eventually (eventually_ge_atTop 1)
  have hr (a : ℝ) : RareCriticalInnovation.ρ a = a^2*RareBlockBudgets.ℓ a := rfl
  have hdlim : Tendsto (fun a : ℝ => 2*(a^2*(RareBlockBudgets.ℓ a)^6))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_two, Real.rpow_natCast, mul_zero] using
      (RareBlockBudgets.power_log (r := 2) (by norm_num) (6:ℕ)).const_mul 2
  have hD : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hdlim
    · filter_upwards [hlog] with a hL
      exact mul_nonneg (Nat.cast_nonneg _) (by rw [hr]; positivity)
    · filter_upwards [hlog] with a hL
      change (B a:ℝ)*RareCriticalInnovation.ρ a ≤ _
      rw [hr]
      calc
        _ ≤ (2*(RareBlockBudgets.ℓ a)^5)*(a^2*RareBlockBudgets.ℓ a) :=
          mul_le_mul_of_nonneg_right (RareBlockBudgets.block_bounds hL).2 (by positivity)
        _ = _ := by ring
  have hN : Tendsto (fun a => (N a:ℝ)*D a) (𝓝[>] (0:ℝ)) (𝓝 τ) := by
    simpa only [N,D,mul_assoc] using complete_blocks n B RareCriticalInnovation.ρ hD hT
      (hlog.mono fun a ha => by rw [hr]; positivity) hB
  have hV : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 C) :=
    RareCriticalActualDeletion.actual_stationary_block_critical μ A hA hn hd hi hne hq0 hq1 hqM hIA
      hkI hroot hna hm u h hH hh
  have hu : ∀ᶠ a : ℝ in 𝓝[>] 0, D a • V a = U a := by
    filter_upwards [hB,hpos,hlog] with a hb ha hL
    have hc : (B a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hrp : 0 < RareCriticalInnovation.ρ a := by rw [hr]; positivity
    have heq : ((RareCriticalInnovation.ρ a : ℝ):ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hrp.ne'
    simp only [D,V,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_inv]
    field_simp [hc,heq]
  have hchar : ∀ᶠ a : ℝ in 𝓝[>] 0, ‖1+D a • V a‖≤1 := by
    filter_upwards [hu] with a ha
    rw [ha,← osc_block_eq_one_add_test μ A hA hn hi hq0 hq1 hqM u h a (B a)]
    have hnorm := norm_integral_le_of_norm_le
      (μ := μ) (g := fun _ : Ω => (1:ℝ)) (f := fun w =>
        osc u h (a*block c 0 (B a) (fun j => A j w)))
      (integrable_const 1) (ae_of_all _ fun _ => (osc_norm_one u h _).le)
    simpa using hnorm
  refine (characteristic_of_scaled_blocks N D V C τ hD hN hV hchar).congr' ?_
  filter_upwards [hu] with a ha
  rw [ha,← osc_block_eq_one_add_test μ A hA hn hi hq0 hq1 hqM u h a (B a)]
end RareStationaryCharacteristicProduct
