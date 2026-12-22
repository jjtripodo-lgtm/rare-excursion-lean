module

public import ExcursionFiniteLyapunov
public import ExcursionInfiniteLyapunov

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.Operator Classical

namespace ExcursionNonintegerLyapunov
noncomputable section
open ExcursionPhysicalCorrector ExcursionTaylorBridge ExcursionPerpetuityAtRoot

/-- The actual almost-sure matrix exponent has the explicit Taylor-subtracted
noninteger singular coefficient, including zero when the tilted mean is infinite. -/
theorem actual_noninteger_lyapunov {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (n : ℕ) {κ : ℝ} (hlo : (n:ℝ) < κ) (hhi : κ < (n:ℝ)+1)
    (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c)) :
    let P := fun t => ∑ j ∈ Finset.range n, jet (B μ (A 0) n) (j+1)*t^(j+1)
    let Δ := ∫ x, ExcursionIncrement.inc κ (perpetuity A x-1) ∂μ
    let L := fun x => (A 0 x)^κ * Real.log (A 0 x)
    (∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ x ∂μ,
      Tendsto (fun m => ExcursionTerminalCorrection.growth (Real.sqrt t) (fun i => A i x) m)
        atTop (𝓝 (ExcursionPhysicalLambda.stationaryRate μ A t))) ∧
    Tendsto (fun t => (ExcursionPhysicalLambda.stationaryRate μ A t - P t)/t^κ)
      (𝓝[>] 0) (𝓝 (if Integrable L μ then (Real.pi/Real.sin (Real.pi*κ)) *
        Δ^2/(κ*∫ x, L x ∂μ) else 0)) := by
  dsimp only
  by_cases hL : Integrable (fun x => (A 0 x)^κ * Real.log (A 0 x)) μ
  · rw [ite_eq_left hL]
    have h := ExcursionFiniteLyapunov.actual_noninteger_finite_tilt μ A hA ha hi hd hnot
      n hlo hhi hki hroot hna hL
    dsimp only at h
    convert h using 3; ring
  · rw [ite_eq_right hL]
    exact ExcursionInfiniteLyapunov.actual_noninteger_infinite_tilt μ A hA ha hi hd hnot
      n hlo hhi hki hroot hna hL

end
end ExcursionNonintegerLyapunov
