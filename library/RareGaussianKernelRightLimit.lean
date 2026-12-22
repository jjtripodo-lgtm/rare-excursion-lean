module

public import RareGaussianKernelEndpoints
public import RareSequenceComparison

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators ENNReal NNReal ProbabilityTheory
noncomputable section
namespace RareGaussianProductGrid
open RareFiniteCharacteristicGrid RareRawStationaryBlock
open RareCompactExperiment RareVisibleCompactBridge ExcursionPerpetuityAtRoot

-- Bounded budget for the dependent stationary experiment and kernel types.
set_option maxHeartbeats 1000000 in
theorem regular_actual_compact_right_limit
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ) (hi : iIndepFun A μ)
    {q : ℝ} (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (hIA : ∀ n, Integrable (A n) μ)
    (hI₂ : Integrable (fun w => (A 0 w)^(2:ℝ)) μ)
    (hSub : (∫ w, (A 0 w)^(2:ℝ) ∂μ)<1)
    (n : ℝ → ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hT : Tendsto (fun a => (n a:ℝ)*a^2) (𝓝[>] (0:ℝ)) (𝓝 τ))
    :
    let c := (1-q)/q
    let D := fun m => n m / RareBlockBudgets.block m
    let V := ∫ w, (Z c 0 (fun j => A j w)-1)^2 ∂μ
    let θ : ℝ≥0 := ⟨2*(τ*(V*(q/(1-q)+1/2))), by
      have _hv : 0 ≤ V := integral_nonneg (fun _ => sq_nonneg _)
      positivity⟩
    ∀ ε > 0, ∀ᶠ m in 𝓝[>] (0:ℝ), ∃ K : Kernel (Fin (D m) → Ω) ℝ,
      ∃ L : Kernel ℝ (Fin (D m) → Ω),
      IsMarkovKernel K ∧ IsMarkovKernel L ∧ ∀ h ∈ Icc (0:ℝ) 1,
        comparison K L
          (RareGridComparison.reweight (Measure.pi (fun _ : Fin (D m) => μ))
            (fun w => ∏ i, (1 + h * (m * block c 0 (RareInteriorSchedule.interior q m) (fun j => A j (w i))))))
          (RareGridComparison.reweight (gaussianReal 0 θ)
            (fun w => Real.exp (RareGaussianLogCharacteristic.logLikelihood θ h w))) ε := by
  dsimp only
  intro ε hε
  apply RareSequenceComparison.eventually_of_seq
  intro a ha
  exact regular_actual_compact μ A hA hn hd hi hq0 hq1 hqM hIA hI₂ hSub
    n hτ hT a ha ε hε

-- Bounded budget for the dependent stationary experiment and kernel types.
set_option maxHeartbeats 1000000 in
theorem critical_actual_compact_right_limit
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hi : iIndepFun A μ) (hne : ¬ A 0 =ᵐ[μ] fun _ => (1:ℝ))
    {q : ℝ} (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (hIA : ∀ n, Integrable (A n) μ)
    (hkI : Integrable (fun w => (A 0 w)^(2:ℝ)) μ)
    (hroot : (∫ w, (A 0 w)^(2:ℝ) ∂μ)=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂μ,
      0 < A 0 w → Real.log (A 0 w) ∈ AddSubgroup.zmultiples b))
    (hm : Integrable (fun w => (A 0 w)^(2:ℝ)*Real.log (A 0 w)) μ)
    (n : ℝ → ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hT : Tendsto (fun a => (n a:ℝ)*RareCriticalInnovation.ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ))
    :
    let c := (1-q)/q
    let D := fun m => n m / RareBlockBudgets.block m
    let Δ := ∫ w, ExcursionIncrement.inc 2 (perpetuity A w-1) ∂μ
    let M := ∫ w, (A 0 w)^(2:ℝ)*Real.log (A 0 w) ∂μ
    let θ : ℝ≥0 := ⟨2*(τ*((c^(2:ℝ)*Δ^2)/(2*M))), by
      have _hc : 0 ≤ c := div_nonneg (by linarith) hq0.le
      have hqM' : (∫ w, A 0 w ∂μ) = q := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hn 0)),
          hqM, ENNReal.toReal_ofReal hq0.le]
        exact (hA 0).aestronglyMeasurable
      have _hm : 0 ≤ M := (critical_log_slope_positive μ (A 0) (hn 0) (hIA 0) hkI hm
        hq1 hqM' hroot).le
      positivity⟩
    ∀ ε > 0, ∀ᶠ m in 𝓝[>] (0:ℝ), ∃ K : Kernel (Fin (D m) → Ω) ℝ,
      ∃ L : Kernel ℝ (Fin (D m) → Ω),
      IsMarkovKernel K ∧ IsMarkovKernel L ∧ ∀ h ∈ Icc (0:ℝ) 1,
        comparison K L
          (RareGridComparison.reweight (Measure.pi (fun _ : Fin (D m) => μ))
            (fun w => ∏ i, (1 + h * (m * block c 0 (RareInteriorSchedule.interior q m) (fun j => A j (w i))))))
          (RareGridComparison.reweight (gaussianReal 0 θ)
            (fun w => Real.exp (RareGaussianLogCharacteristic.logLikelihood θ h w))) ε := by
  dsimp only
  intro ε hε
  apply RareSequenceComparison.eventually_of_seq
  intro a ha
  exact critical_actual_compact μ A hA hn hd hi hne hq0 hq1 hqM hIA hkI hroot hna hm
    n hτ hT a ha ε hε

end RareGaussianProductGrid
