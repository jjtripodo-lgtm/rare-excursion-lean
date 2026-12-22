module

public import RareHeavyStationaryBlock
public import RareCriticalStationaryBlock

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators
noncomputable section
namespace RareStationaryResized
open RareHeavyActualDeletion RareCriticalActualDeletion
open RareRawStationaryBlock RareBlockCharacteristic ExcursionPerpetuityAtRoot
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
-- Bounded elaboration for the scheduled original-word limits.
set_option maxHeartbeats 600000 in
theorem actual_stationary_heavy_at
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hi : iIndepFun A μ) (hne : ¬ A 0 =ᵐ[μ] fun _ => (1:ℝ))
    {k q H : ℝ} (hk1 : 1<k) (hk2 : k<2) (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (hIA : ∀ n, Integrable (A n) μ)
    (hkI : Integrable (fun w => (A 0 w)^k) μ) (hroot : (∫ w, (A 0 w)^k ∂μ)=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂μ,
      0 < A 0 w → Real.log (A 0 w) ∈ AddSubgroup.zmultiples b))
    (hm : Integrable (fun w => (A 0 w)^k*Real.log (A 0 w)) μ)
    (u h : J → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H)
    (m : ℝ → ℕ) (hmInf : Tendsto m (𝓝[>] (0:ℝ)) atTop)
    (hmb : ∀ᶠ a in 𝓝[>] (0:ℝ), m a ≤ RareBlockBudgets.block a) :
    let c := (1-q)/q
    let X := fun w => perpetuity A w-1
    let Δ := ∫ w, ExcursionIncrement.inc k (X w) ∂μ
    let M := ∫ w, (A 0 w)^k*Real.log (A 0 w) ∂μ
    let U := fun (a : ℝ) n => ∫ w, test u h (a*block c 0 n (fun j => A j w)) ∂μ
    Tendsto (fun a : ℝ => (a^(-k) • U a (m a))/(m a:ℂ))
      (𝓝[>] (0:ℝ))
      (𝓝 (((c^k*Δ^2)/M) • (∫ x in Ioi (0:ℝ), x^(-1-k) • test u h x))) := by
  dsimp only
  let c := (1-q)/q
  let U := fun (a : ℝ) n => ∫ w, test u h (a*block c 0 n (fun j => A j w)) ∂μ
  have z (a : ℝ) : U a 0=0 := by
    simp [U,block,(gaussian_coefficient u h).1]
  let X := fun w => perpetuity A w-1
  let Δ := ∫ w, ExcursionIncrement.inc k (X w) ∂μ
  let M := ∫ w, (A 0 w)^k*Real.log (A 0 w) ∂μ
  let C : ℂ := ((c^k*Δ^2)/M) • (∫ x in Ioi (0:ℝ), x^(-1-k) • test u h x)
  apply block_of_scheduled_increments U m k C z hmInf
  · exact fun N hN hNB => normalized_increment μ A hA hn hd hi hne hk1 hk2 hq0 hq1 hqM hIA hkI
      hroot hna hm u h hH hh N hN (hNB.mp (hmb.mono fun _ hma hna => hna.trans hma))
  · intro j
    have hj : ∀ᶠ a in 𝓝[>] (0:ℝ), j ≤ RareBlockBudgets.block a :=
      manuscript_depth_diverges.eventually (eventually_ge_atTop j)
    obtain ⟨D,hD⟩ := RareHeavyActualEarly.normalized_early_uniform μ A hA hn hd hi hne hk1 hk2 hq0 hq1
      hqM hIA hkI hroot hna u h hH hh (fun _ => j) hj
    refine ⟨D+‖C‖,?_⟩
    filter_upwards [hD] with a ha
    have hD₀ : ‖a^(-k) • (U a (j+1)-U a j)‖ ≤ D := ha
    exact (norm_sub_le (a^(-k) • (U a (j+1)-U a j)) C).trans (add_le_add_left hD₀ ‖C‖)

-- Bounded elaboration for the scheduled original-word limits.
set_option maxHeartbeats 600000 in
theorem actual_stationary_critical_at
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
    (m : ℝ → ℕ) (hmInf : Tendsto m (𝓝[>] (0:ℝ)) atTop)
    (hmb : ∀ᶠ a in 𝓝[>] (0:ℝ), m a ≤ RareBlockBudgets.block a) :
    let c := (1-q)/q
    let X := fun w => perpetuity A w-1
    let Δ := ∫ w, ExcursionIncrement.inc 2 (X w) ∂μ
    let M := ∫ w, (A 0 w)^(2:ℝ)*Real.log (A 0 w) ∂μ
    let U := fun (a : ℝ) n => ∫ w, test u h (a*block c 0 n (fun j => A j w)) ∂μ
    Tendsto (fun a : ℝ => ((RareCriticalInnovation.ρ a)⁻¹ • U a (m a))/(m a:ℂ))
      (𝓝[>] (0:ℝ))
      (𝓝 (((c^(2:ℝ)*Δ^2)/(2*M)) • test₂ u h 0)) := by
  dsimp only
  let c := (1-q)/q
  let U := fun (a : ℝ) n => ∫ w, test u h (a*block c 0 n (fun j => A j w)) ∂μ
  have z (a : ℝ) : U a 0=0 := by
    simp [U,block,(gaussian_coefficient u h).1]
  let X := fun w => perpetuity A w-1
  let Δ := ∫ w, ExcursionIncrement.inc 2 (X w) ∂μ
  let M := ∫ w, (A 0 w)^(2:ℝ)*Real.log (A 0 w) ∂μ
  let C : ℂ := ((c^(2:ℝ)*Δ^2)/(2*M)) • test₂ u h 0
  apply block_of_scheduled_critical_increments U m C z hmInf
  · exact fun N hN hNB => normalized_critical_increment μ A hA hn hd hi hne hq0 hq1 hqM hIA hkI
      hroot hna hm u h hH hh N hN (hNB.mp (hmb.mono fun _ hma hna => hna.trans hma))
  · intro j
    have hj : ∀ᶠ a in 𝓝[>] (0:ℝ), j ≤ RareBlockBudgets.block a :=
      RareHeavyActualDeletion.manuscript_depth_diverges.eventually (eventually_ge_atTop j)
    obtain ⟨D,hD⟩ := RareCriticalActualEarly.normalized_critical_early_uniform μ A hA hn hd hi hne hq0 hq1
      hqM hIA hkI hroot hna hm u h hH hh (fun _ => j) hj
    refine ⟨D+‖C‖,?_⟩
    filter_upwards [hD] with a ha
    have hD₀ : ‖(RareCriticalInnovation.ρ a)⁻¹ • (U a (j+1)-U a j)‖ ≤ D := ha
    exact (norm_sub_le ((RareCriticalInnovation.ρ a)⁻¹ • (U a (j+1)-U a j)) C).trans (add_le_add_left hD₀ ‖C‖)
end RareStationaryResized
