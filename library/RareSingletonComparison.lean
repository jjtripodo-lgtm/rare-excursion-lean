module

public import RareRawExperimentChain
public import Mathlib.Probability.Kernel.Composition.CompNotation

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
namespace RareSequenceComparison
open RareExperimentTriangle

/-- With only one possible parameter, each experiment can ignore its input
and redraw exactly the target observation law. -/
theorem compare_singleton {Θ X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Θ → Measure X) (Q : Θ → Measure Y) (t : Θ)
    [IsProbabilityMeasure (P t)] [IsProbabilityMeasure (Q t)] :
    compare P Q ({t} : Set Θ) 0 := by
  refine ⟨Kernel.const X (Q t), Kernel.const Y (P t), inferInstance, inferInstance, ?_⟩
  intro s hs
  rcases Set.mem_singleton_iff.mp hs with rfl
  simp only [Measure.const_comp, measure_univ, one_smul, eventBound, sub_self, abs_zero,
    le_refl, implies_true, and_self]

end RareSequenceComparison

namespace RarePhysicalFamilyApprox
open RareSequenceComparison

/-- At H=0 the original observation experiment has zero discrepancy from
any proposed (probability-normalized) one-parameter limit experiment.
This boundary does not need positive-H exposure or root hypotheses. -/
theorem originalObservationLaw_compare_zero {Y T : Type*} [MeasurableSpace Y] [MeasurableSpace T]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q : ℝ} (a : ℝ) (N : ℕ) (hq : 0 ≤ q) (hq1 : q < 1) (Q : ℝ → Measure T)
    [IsProbabilityMeasure (Q 0)] :
    compare (originalObservationLaw μ ν q a N) Q (Icc (0 : ℝ) 0) 0 := by
  have := originalObservationLaw_probability (a := a) (h := 0) μ ν N hq hq1 (by simp) (by simp)
  rw [Icc_self]
  exact compare_singleton (originalObservationLaw μ ν q a N) Q 0

end RarePhysicalFamilyApprox
