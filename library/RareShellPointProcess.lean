module

public import RareCutoffPointLaplace
public import RarePoissonShellInputs

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareCutoffCompound
noncomputable section

/-- The physical random counting measure, with disjoint shell labels retained
only in its construction. The returned measure is on the original mark line. -/
def shellPointProcess (w : ℕ → CountMarks ℝ) : Measure ℝ :=
  Measure.sum (fun n => pointMeasure (w n))

theorem shellPointProcess_apply (w : ℕ → CountMarks ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    shellPointProcess w S = ∑' n, pointMeasure (w n) S :=
  Measure.sum_apply _ hS

theorem measurable_shellPointProcess : Measurable shellPointProcess := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [shellPointProcess_apply _ hs]
  exact Measurable.tsum (fun n => ((Measure.measurable_coe hs).comp
    measurable_pointMeasure).comp (measurable_pi_apply n))

theorem shellPointProcess_lintegral (w : ℕ → CountMarks ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x, f x ∂shellPointProcess w) = ∑' n, ∫⁻ x, f x ∂pointMeasure (w n) :=
  lintegral_sum_measure _ _

end
end RareCutoffCompound
