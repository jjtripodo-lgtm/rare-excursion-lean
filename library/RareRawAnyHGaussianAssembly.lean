module

public import RareCanonicalAnyHDensity
public import RareGaussianExperiment

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareSequenceComparison RareBlockBudgets

theorem raw_gaussian_anyH_from_product
    {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ)
    (hr : ∀ y, 0≤r y) (h1 : (∫ y, r y ∂μ)=1)
    (y₀ : Y) {q H : ℝ} (n : ℝ → ℕ) (hq : 0<q) (hq1 : q<1) (v : ℝ≥0)
    (hb₁ : ∀ δ > 0, compactStationaryComparison μ ν r q H n δ)
    (hb₂ : let P := Measure.infinitePi (fun _ : ℕ => μ)
      let N (a : ℝ) := n a / block a
      ∀ ε > 0, ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ K : Kernel (Fin (N a) → ℕ → Y) ℝ,
        ∃ L : Kernel ℝ (Fin (N a) → ℕ → Y),
        IsMarkovKernel K ∧ IsMarkovKernel L ∧ ∀ h ∈ Icc (0:ℝ) H,
          RareCompactExperiment.comparison K L
            (RareGridComparison.reweight (Measure.pi (fun _ : Fin (N a) => P))
              (fun w => ∏ i, (1+h*(a*RareRawStationaryBlock.block ((1-q)/q) 0
                (RareInteriorSchedule.interior q a) (fun j => q*r (w i j))))))
            (RareGridComparison.reweight (gaussianReal 0 v)
              (fun z => Real.exp (RareGaussianLogCharacteristic.logLikelihood v h z))) ε) :
    ∀ δ > 0, ∀ᶠ a in 𝓝[>] (0:ℝ),
      compare (originalObservationLaw μ ν q a (n a))
        (fun h => gaussianReal ((v:ℝ)*h) v) (Icc 0 H) δ := by
  apply raw_from_exact_interior_product μ ν r mr ir hr h1 y₀ n hq hq1
    (fun h => gaussianReal ((v:ℝ)*h) v) (fun _ _ => inferInstance) hb₁
  intro δ hδ
  have hl : Tendsto (fun a => H*(a*(block a:ℝ))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using RareBlockBudgets.terminal.const_mul H
  have hsmall := hl.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  filter_upwards [hb₂ δ hδ, hsmall, self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
    RareBlockBudgets.log_tends.eventually (eventually_ge_atTop 1)] with a hc hb ha hl
  obtain ⟨K,L,hK,hL,he⟩ := hc
  have hD : 0 < strip (2/(-Real.log q)) a := Nat.ceil_pos.mpr (mul_pos
    (div_pos (by norm_num) (by linarith [Real.log_neg hq hq1])) (zero_lt_one.trans_le hl))
  refine ⟨K,L,hK,hL,fun h hh => ?_⟩
  have hs : (block a:ℝ)*(h*a) ≤ 1/2 := by
    calc
      _ = h*(a*(block a:ℝ)) := by ring
      _ ≤ H*(a*(block a:ℝ)) := mul_le_mul_of_nonneg_right hh.2 (mul_nonneg ha.le (Nat.cast_nonneg _))
      _ ≤ _ := hb.le
  have hsrc := canonicalBlocks_likelihood_anyH μ r mr hr ir h1 hq hq1
    (mul_nonneg hh.1 ha.le) hD hs n y₀
  have htar : RareGridComparison.reweight (gaussianReal 0 v)
      (fun z => Real.exp (RareGaussianLogCharacteristic.logLikelihood v h z)) =
      gaussianReal ((v:ℝ)*h) v := RareGaussianExperiment.alternative_eq_shift v h
  have hj := he h hh
  rw [← hsrc, htar] at hj
  exact ⟨fun S hS => by rw [abs_sub_comm]; exact hj.1 S hS,
    fun S hS => by rw [abs_sub_comm]; exact hj.2 S hS⟩

end RarePhysicalFamilyApprox
