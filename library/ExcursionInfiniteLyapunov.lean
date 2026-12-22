module

public import ExcursionActualInfiniteTilt
public import ExcursionPhysicalNoninteger

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.Operator

namespace ExcursionInfiniteLyapunov
noncomputable section
open ExcursionPhysicalCorrector ExcursionTaylorBridge

/-- The actual matrix exponent has no order-`t^κ` term at any noninteger
moment root with infinite tilted logarithmic mean. -/
theorem actual_noninteger_infinite_tilt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (n : ℕ) {κ : ℝ} (hlo : (n:ℝ) < κ) (hhi : κ < (n:ℝ)+1)
    (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c))
    (hInf : ¬ Integrable (fun x => (A 0 x)^κ * Real.log (A 0 x)) μ) :
    let P := fun t => ∑ j ∈ Finset.range n, jet (B μ (A 0) n) (j+1)*t^(j+1)
    (∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ x ∂μ,
      Tendsto (fun m => ExcursionTerminalCorrection.growth (Real.sqrt t) (fun i => A i x) m)
        atTop (𝓝 (ExcursionPhysicalLambda.stationaryRate μ A t))) ∧
    Tendsto (fun t => (ExcursionPhysicalLambda.stationaryRate μ A t - P t)/t^κ)
      (𝓝[>] 0) (𝓝 0) := by
  exact ExcursionPhysicalNoninteger.stationary_to_actual_lyapunov μ A hA ha hi hd hnot n
    ((Nat.cast_nonneg n).trans_lt hlo) hlo hhi hki hroot 0
    (ExcursionActualInfiniteTilt.actual_infinite_residual_zero μ A hA ha hi hd hnot
      n hlo hhi hki hroot hna hInf)

end
end ExcursionInfiniteLyapunov
