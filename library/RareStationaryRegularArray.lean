module

public import RareRegularStationaryBlock
public import RareStationaryHeavyArray
public import RareInteriorSchedule

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators
noncomputable section
namespace RareStationaryResized
open RareRegularActualDeletion RareRawStationaryBlock RareBlockCharacteristic ExcursionPerpetuityAtRoot
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

-- Bounded budget for elaborating the two original-word analytical endpoints.
set_option maxHeartbeats 600000 in
theorem actual_stationary_regular_at
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hi : iIndepFun A μ)
    {q H : ℝ} (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (hIA : ∀ n, Integrable (A n) μ)
    (hI₂ : Integrable (fun w => (A 0 w)^(2:ℝ)) μ)
    (hSub : (∫ w, (A 0 w)^(2:ℝ) ∂μ)<1)
    (u h : J → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H)
    (m : ℝ → ℕ) (hmInf : Tendsto m (𝓝[>] (0:ℝ)) atTop)
    (hmb : ∀ᶠ a in 𝓝[>] (0:ℝ), m a ≤ RareBlockBudgets.block a) :
    let c := (1-q)/q
    let Z0 := fun w => Z c 0 (fun j => A j w)
    let V := ∫ w, (Z0 w-1)^2 ∂μ
    let U := fun (a : ℝ) n => ∫ w, test u h (a*block c 0 n (fun j => A j w)) ∂μ
    Tendsto (fun a : ℝ => ((a^2)⁻¹ • U a (m a))/(m a:ℂ))
      (𝓝[>] (0:ℝ))
      (𝓝 ((V*(q/(1-q)+1/2)) • test₂ u h 0)) := by
  dsimp only
  let c := (1-q)/q
  let U := fun (a : ℝ) n => ∫ w, test u h (a*block c 0 n (fun j => A j w)) ∂μ
  have z (a : ℝ) : U a 0=0 := by
    simp [U,block,(gaussian_coefficient u h).1]
  let V := ∫ w, (Z c 0 (fun j => A j w)-1)^2 ∂μ
  let C : ℂ := (V*(q/(1-q)+1/2)) • test₂ u h 0
  apply block_of_scheduled_regular_increments U m C z hmInf
  · exact fun N hN hNB => normalized_regular_increment μ A hA hn hd hi hq0 hq1 hqM hIA hI₂ hSub u h hH hh N hN (hNB.mp (hmb.mono fun _ hma hna => hna.trans hma))
  · intro j
    have hj : ∀ᶠ a in 𝓝[>] (0:ℝ), j ≤ RareBlockBudgets.block a :=
      RareHeavyActualDeletion.manuscript_depth_diverges.eventually (eventually_ge_atTop j)
    obtain ⟨D,hD⟩ := RareRegularActualEarly.normalized_regular_early μ A hA hn hd hi hq0 hq1
      hqM hIA hI₂ hSub u h hH hh (fun _ => j) hj
    refine ⟨D+‖C‖,?_⟩
    filter_upwards [hD] with a ha
    have hD₀ : ‖(a^2)⁻¹ • (U a (j+1)-U a j)‖ ≤ D := ha
    exact (norm_sub_le ((a^2)⁻¹ • (U a (j+1)-U a j)) C).trans (add_le_add_left hD₀ ‖C‖)
end RareStationaryResized

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators
noncomputable section
namespace RareStationaryCharacteristicProduct
open RareRawStationaryBlock RareBlockCharacteristic ExcursionPerpetuityAtRoot
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

-- Bounded elaboration budget for the regular original-word array.
set_option maxHeartbeats 600000 in
theorem stationary_regular_product_at
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hi : iIndepFun A μ)
    {q H : ℝ} (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (hIA : ∀ n, Integrable (A n) μ)
    (hI₂ : Integrable (fun w => (A 0 w)^(2:ℝ)) μ)
    (hSub : (∫ w, (A 0 w)^(2:ℝ) ∂μ)<1)
    (u h : J → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H)
    (m N : ℝ → ℕ) (hmInf : Tendsto m (𝓝[>] (0:ℝ)) atTop)
    (hmb : ∀ᶠ a in 𝓝[>] (0:ℝ), m a ≤ RareBlockBudgets.block a) {τ : ℝ}
    (hT : Tendsto (fun a => (N a:ℝ)*((m a:ℝ)*a^2)) (𝓝[>] (0:ℝ)) (𝓝 τ)) :
    let c := (1-q)/q
    let V := ∫ w, (Z c 0 (fun j => A j w)-1)^2 ∂μ
    Tendsto (fun a : ℝ => (∫ w, osc u h (a*block c 0 (m a) (fun j => A j w)) ∂μ)^(N a))
      (𝓝[>] (0:ℝ))
      (𝓝 (Complex.exp (τ • ((V*(q/(1-q)+1/2)) • test₂ u h 0)))) := by
  dsimp only
  let B := m
  let c := (1-q)/q
  let var := ∫ w, (Z c 0 (fun j => A j w)-1)^2 ∂μ
  let C : ℂ := (var*(q/(1-q)+1/2)) • test₂ u h 0
  let U (a : ℝ) := ∫ w, test u h (a*block c 0 (B a) (fun j => A j w)) ∂μ
  let V (a : ℝ) := ((a^2)⁻¹ • U a)/(B a:ℂ)
  let D (a : ℝ) := (B a:ℝ)*a^2
  have hB := hmInf.eventually (eventually_gt_atTop 0)
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0<a := self_mem_nhdsWithin
  have hlog : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 1≤RareBlockBudgets.ℓ a :=
    RareBlockBudgets.log_tends.eventually (eventually_ge_atTop 1)
  have hDall : Tendsto (fun a : ℝ => (RareBlockBudgets.block a:ℝ)*a^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ha : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using ((RareBlockBudgets.terminal).mul ha).congr
      (fun a => by rw [pow_two]; ring)
  have hD : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) ?_ hDall
    filter_upwards [hmb] with a ha
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (sq_nonneg a)
  have hN : Tendsto (fun a => (N a:ℝ)*D a) (𝓝[>] (0:ℝ)) (𝓝 τ) := hT
  have hV : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 C) :=
    RareStationaryResized.actual_stationary_regular_at μ A hA hn hd hi hq0 hq1 hqM hIA
      hI₂ hSub u h hH hh m hmInf hmb
  have hu : ∀ᶠ a : ℝ in 𝓝[>] 0, D a • V a = U a := by
    filter_upwards [hB,hpos,hlog] with a hb ha hL
    have hc : (B a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hrp : 0 < a^2 := by positivity
    have heq : ((a^2 : ℝ):ℂ) ≠ 0 :=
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

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators
noncomputable section
namespace RareStationaryCharacteristicProduct
open RareRawStationaryBlock RareBlockCharacteristic ExcursionPerpetuityAtRoot
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

theorem regular_block_scale_zero :
    Tendsto (fun a : ℝ => (RareBlockBudgets.block a:ℝ)*a^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [mul_zero] using ((RareBlockBudgets.terminal).mul ha).congr
    (fun a => by rw [pow_two]; ring)

-- Bounded elaboration budget for the regular original-word specialization.
set_option maxHeartbeats 600000 in
theorem stationary_regular_product
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hi : iIndepFun A μ)
    {q H : ℝ} (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (hIA : ∀ n, Integrable (A n) μ)
    (hI₂ : Integrable (fun w => (A 0 w)^(2:ℝ)) μ)
    (hSub : (∫ w, (A 0 w)^(2:ℝ) ∂μ)<1)
    (u h : J → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H)
    (n : ℝ → ℕ) {τ : ℝ}
    (hT : Tendsto (fun a => (n a:ℝ)*a^2) (𝓝[>] (0:ℝ)) (𝓝 τ)) :
    let c := (1-q)/q
    let V := ∫ w, (Z c 0 (fun j => A j w)-1)^2 ∂μ
    Tendsto (fun a : ℝ => (∫ w, osc u h (a*block c 0 ((RareBlockBudgets.block) a) (fun j => A j w)) ∂μ)^(n a/RareBlockBudgets.block a))
      (𝓝[>] (0:ℝ))
      (𝓝 (Complex.exp (τ • ((V*(q/(1-q)+1/2)) • test₂ u h 0)))) := by
  dsimp only
  have hN := complete_blocks n RareBlockBudgets.block (fun a : ℝ => a^2)
    regular_block_scale_zero hT (Eventually.of_forall fun a => sq_nonneg a)
    (RareHeavyActualDeletion.manuscript_depth_diverges.eventually (eventually_gt_atTop 0))
  exact stationary_regular_product_at μ A hA hn hd hi hq0 hq1 hqM hIA hI₂ hSub u h hH hh
    RareBlockBudgets.block (fun a => n a/RareBlockBudgets.block a)
    RareHeavyActualDeletion.manuscript_depth_diverges (Eventually.of_forall fun _ => le_rfl)
    (by simpa only [mul_assoc] using hN)


-- Bounded elaboration budget for the regular original-word specialization.
set_option maxHeartbeats 600000 in
theorem interior_stationary_regular_product
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hi : iIndepFun A μ)
    {q H : ℝ} (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (hIA : ∀ n, Integrable (A n) μ)
    (hI₂ : Integrable (fun w => (A 0 w)^(2:ℝ)) μ)
    (hSub : (∫ w, (A 0 w)^(2:ℝ) ∂μ)<1)
    (u h : J → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H)
    (n : ℝ → ℕ) {τ : ℝ}
    (hT : Tendsto (fun a => (n a:ℝ)*a^2) (𝓝[>] (0:ℝ)) (𝓝 τ)) :
    let c := (1-q)/q
    let V := ∫ w, (Z c 0 (fun j => A j w)-1)^2 ∂μ
    Tendsto (fun a : ℝ => (∫ w, osc u h (a*block c 0 ((RareInteriorSchedule.interior q) a) (fun j => A j w)) ∂μ)^(n a/RareBlockBudgets.block a))
      (𝓝[>] (0:ℝ))
      (𝓝 (Complex.exp (τ • ((V*(q/(1-q)+1/2)) • test₂ u h 0)))) := by
  dsimp only
  have hN := RareInteriorSchedule.retained_exposure hq0 hq1 n (fun a : ℝ => a^2)
    regular_block_scale_zero hT (Eventually.of_forall fun a => sq_nonneg a)
  exact stationary_regular_product_at μ A hA hn hd hi hq0 hq1 hqM hIA hI₂ hSub u h hH hh
    (RareInteriorSchedule.interior q) (fun a => n a/RareBlockBudgets.block a)
    (RareInteriorSchedule.retained_diverges hq0 hq1)
    (Eventually.of_forall fun a => Nat.sub_le ..)
    (by simpa only [mul_assoc] using hN)

end RareStationaryCharacteristicProduct
end
