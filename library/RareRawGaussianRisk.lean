module

public import RareRawExperimentChain
public import RareCompareRiskLimit
public import RareGaussianMinimax

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareSequenceComparison RareRandomizedRiskTransfer RareGaussianRisk

theorem raw_gaussian_bracket_risk_limit {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q : ℝ} (hq : 0≤q) (hq1 : q<1) (n : ℝ → ℕ)
    (v : ℝ≥0) (hv : v ≠ 0)
    {H b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ H)
    (ha : ∀ ε > 0, ∀ᶠ a in 𝓝[>] (0:ℝ),
      compare (originalObservationLaw μ ν q a (n a))
        (fun h => gaussianReal ((v:ℝ)*h) v) (Icc 0 H) ε) :
    Tendsto (fun a => value (originalObservationLaw μ ν q a (n a) 0)
      (fun t : Icc b c => originalObservationLaw μ ν q a (n a) t)) (𝓝[>] (0:ℝ))
        (𝓝 (2 * normalTail (b * Real.sqrt (v:ℝ) / 2))) := by
  have hH : 0 ≤ H := hb.le.trans (hbc.trans hc)
  let F := 𝓝[>] (0:ℝ)
  have hL : Tendsto (fun a : ℝ => H*a) F (𝓝 0) := by
    have h0 : Tendsto (fun a : ℝ => a) F (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h0.const_mul H
  have hprob : ∀ᶠ a in F, ∀ t ∈ Icc 0 H, IsProbabilityMeasure
      (originalObservationLaw μ ν q a (n a) t) := by
    filter_upwards [hL.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),
      self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a hh han
    intro t ht
    exact originalObservationLaw_probability _ _ _ hq hq1 (mul_nonneg ht.1 han.le)
      ((mul_le_mul_of_nonneg_right ht.2 han.le).trans hh.le)
  have e := compare_risk_limit (fun a => originalObservationLaw μ ν q a (n a))
    (fun h => gaussianReal ((v:ℝ)*h) v) (Icc 0 H) (Icc b c)
    (fun _ ht => ⟨hb.le.trans ht.1,ht.2.trans hc⟩)
    ⟨b,le_rfl,hbc⟩ 0 ⟨le_rfl,hH⟩ hprob (fun _ _ => inferInstance) ha
  rw [mul_zero,gaussian_bracket_minimax v hv hb hbc] at e
  exact e

end RarePhysicalFamilyApprox
