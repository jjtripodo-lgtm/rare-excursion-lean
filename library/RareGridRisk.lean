module

public import RareFiniteCharacteristicGrid

@[expose] public section

open MeasureTheory Filter
open scoped Topology
namespace RareGridRisk

/-- The sum-of-errors risk is a bounded continuous statistic of the
likelihood. Convergence of risks requires no tail moment beyond that
already used to obtain characteristic convergence. -/
theorem minimum_risk_limit
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] {k : ℕ}
    (U : ∀ n, Ω n → RareFiniteCharacteristicGrid.Grid k)
    (V : Ξ → RareFiniteCharacteristicGrid.Grid k)
    (hU : ∀ n, Measurable (U n)) (hV : Measurable V)
    (h : ∀ t, Tendsto (fun n => charFun ((μ n).map (U n)) t) atTop
      (𝓝 (charFun (ν.map V) t))) (j : Fin k) :
    Tendsto (fun n => ∫ ω, min 1 (Real.exp ((U n ω).ofLp j)) ∂(μ n)) atTop
      (𝓝 (∫ x, min 1 (Real.exp ((V x).ofLp j)) ∂ν)) := by
  let g : (Fin k → ℝ) → ℝ := fun x => max 0 (min 1 (x j))
  have hg : Continuous g := continuous_const.max (continuous_const.min (continuous_apply j))
  have hB : ∀ x, |g x| ≤ 1 := by
    intro x
    dsimp [g]
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hh := RareFiniteCharacteristicGrid.likelihood_tests μ ν U V hU hV h g hg 1 hB
  have hg' (x : RareFiniteCharacteristicGrid.Grid k) :
      g (RareFiniteCharacteristicGrid.toLikelihood x) = min 1 (Real.exp (x.ofLp j)) :=
    max_eq_right (le_min zero_le_one (Real.exp_pos _).le)
  simpa only [hg'] using hh

end RareGridRisk
