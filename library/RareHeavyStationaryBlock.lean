module

public import RareHeavyAggregateCriterion
public import RareHeavyActualEarly

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators
noncomputable section
namespace RareHeavyActualDeletion
open RareRawStationaryBlock RareBlockCharacteristic ExcursionPerpetuityAtRoot
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

theorem manuscript_depth_diverges :
    Tendsto RareBlockBudgets.block (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.2
  intro j
  filter_upwards [RareBlockBudgets.log_tends.eventually (eventually_ge_atTop (max 1 (j:ℝ)))] with a ha
  have hj : (j:ℝ) ≤ RareBlockBudgets.ℓ a := (le_max_right _ _).trans ha
  have h1 : 1 ≤ RareBlockBudgets.ℓ a := (le_max_left _ _).trans ha
  have hpow : RareBlockBudgets.ℓ a ≤ RareBlockBudgets.ℓ a ^ 5 := le_self_pow₀ h1 (by decide)
  have hh := hj.trans (hpow.trans (RareBlockBudgets.block_bounds h1).1)
  exact_mod_cast hh

-- Bounded budget for elaborating the two original-word analytical endpoints.
set_option maxHeartbeats 600000 in
theorem actual_stationary_block_heavy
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
    :
    let c := (1-q)/q
    let X := fun w => perpetuity A w-1
    let Δ := ∫ w, ExcursionIncrement.inc k (X w) ∂μ
    let M := ∫ w, (A 0 w)^k*Real.log (A 0 w) ∂μ
    let U := fun (a : ℝ) n => ∫ w, test u h (a*block c 0 n (fun j => A j w)) ∂μ
    Tendsto (fun a : ℝ => (a^(-k) • U a (RareBlockBudgets.block a))/(RareBlockBudgets.block a:ℂ))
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
  apply block_of_scheduled_increments U RareBlockBudgets.block k C z manuscript_depth_diverges
  · exact fun N hN hNB => normalized_increment μ A hA hn hd hi hne hk1 hk2 hq0 hq1 hqM hIA hkI
      hroot hna hm u h hH hh N hN hNB
  · intro j
    have hj : ∀ᶠ a in 𝓝[>] (0:ℝ), j ≤ RareBlockBudgets.block a :=
      manuscript_depth_diverges.eventually (eventually_ge_atTop j)
    obtain ⟨D,hD⟩ := RareHeavyActualEarly.normalized_early_uniform μ A hA hn hd hi hne hk1 hk2 hq0 hq1
      hqM hIA hkI hroot hna u h hH hh (fun _ => j) hj
    refine ⟨D+‖C‖,?_⟩
    filter_upwards [hD] with a ha
    have hD₀ : ‖a^(-k) • (U a (j+1)-U a j)‖ ≤ D := ha
    exact (norm_sub_le (a^(-k) • (U a (j+1)-U a j)) C).trans (add_le_add_left hD₀ ‖C‖)
end RareHeavyActualDeletion
