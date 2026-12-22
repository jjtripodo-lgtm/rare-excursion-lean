module

public import RareGaussianGridKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators ENNReal NNReal ProbabilityTheory
noncomputable section
namespace RareGaussianProductGrid
open RareFiniteCharacteristicGrid

open RareCompactExperiment RareVisibleCompactBridge in
theorem scaled_gaussian_of_weak_compact {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (N : ℕ → ℕ) (z : ℕ → Ω → ℝ)
    (mz : ∀ n, Measurable (z n)) (iz : ∀ n, Integrable (z n) μ)
    (bz : ∀ n w, -(1/2:ℝ) ≤ z n w) (cz : ∀ n, ∫ w, z n w ∂μ = 0)
    (v : ℝ≥0) (H : ℝ)
    (hw : ∀ (k : ℕ) (h : Fin k → ℝ), (∀ i, h i ∈ Icc (0:ℝ) 1) →
      TendstoInDistribution (fun m => gridLogs (N := N m) h (z m)) atTop
        (gaussianLogs v (fun i => H*h i)) (μ := fun m => Measure.pi (fun _ : Fin (N m) => μ))
        (μ' := gaussianReal 0 v)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∃ K : Kernel (Fin (N n) → Ω) ℝ, ∃ L : Kernel ℝ (Fin (N n) → Ω),
      IsMarkovKernel K ∧ IsMarkovKernel L ∧ ∀ a ∈ Icc (0:ℝ) 1,
        RareCompactExperiment.comparison K L
          (RareGridComparison.reweight (null N (fun _ => μ) n) (density N z n a))
          (RareGridComparison.reweight (gaussianReal 0 v)
            (fun w => Real.exp (RareGaussianLogCharacteristic.logLikelihood v (H*a) w))) ε := by
  let g (a : ℝ) := RareGaussianLogCharacteristic.logLikelihood v (H*a)
  have eqg (a w : ℝ) :
      toLikelihood (gaussianLogs v (fun _ : Fin 1 => H*a) w) 0 = Real.exp (g a w) := rfl
  apply visible_product_compact N (fun _ => μ) (gaussianReal 0 v) z g
  · intro a _
    exact (measurable_pi_apply (0:Fin 1)).comp
      (RareGaussianExperiment.logs_measurable v (fun _ : Fin 1 => H*a))
  · intro a _
    simpa only [eqg] using (gaussian_likelihood_mean v (fun _ : Fin 1 => H*a) 0).1
  · intro a _
    simpa only [eqg] using (gaussian_likelihood_mean v (fun _ : Fin 1 => H*a) 0).2
  · exact mz
  · exact iz
  · exact bz
  · exact cz
  · intro k h hh t
    have hx := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (hw k h hh).tendsto t
    have eq₁ (m : ℕ) : logGrid (fun j w => Real.log (density N z m (h j) w)) =
        gridLogs h (z m) := by
      funext w
      unfold logGrid gridLogs
      congr 1
      funext j
      change Real.log (∏ i, (1 + h j * z m (w i))) = ∑ i, Real.log (1 + h j * z m (w i))
      apply Real.log_prod
      intro i _
      have hb := bz m (w i)
      have h₀ := (hh j).1
      have h₁ := (hh j).2
      have he := mul_le_mul_of_nonneg_left hb h₀
      exact (show 0 < 1 + h j * z m (w i) by linarith).ne'
    rw [show logGrid (fun i => g (h i)) = gaussianLogs v (fun i => H*h i) by rfl]
    simp_rw [eq₁, null]
    exact hx

end RareGaussianProductGrid
