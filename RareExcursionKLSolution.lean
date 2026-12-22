module

public import RareExcursionStatements
public import RareExcursionLiteralKL

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open MeasureTheory
namespace RareExcursionKLPublished
variable {Y : Type*} [MeasurableSpace Y]
open RareExcursionKLSpec
private theorem add_finiteness (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hAC : ν ≪ μ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (scale : ℝ → ℝ) (c : ℝ)
    (native : ∃ d : ℝ → ℝ, (∀ a ≥ 0, a ≤ q → a+q < 1 →
      Tendsto (fun n : ℕ => (reverseKL μ ν q a n).toReal/(n:ℝ)) atTop (𝓝 (d a)) ∧
      (2*a ≤ 1-q → ∀ n : ℕ, |(reverseKL μ ν q a n).toReal-(n:ℝ)*d a| ≤ 19*a/(1-q))) ∧
      Tendsto (fun a => d a/scale a) (𝓝[>] (0:ℝ)) (𝓝 c)) :
    RateLaw μ ν q scale c := by
  obtain ⟨d, hd, hc⟩ := native
  refine ⟨d, ?_, hc⟩
  intro a ha haq has
  exact ⟨fun n => RareExcursionLiteralKL.finite_word_reverse_kl a q μ ν hAC ha (by linarith)
    hq.le hq1 n, (hd a ha haq has).1, (hd a ha haq has).2⟩

theorem reverse_entropy_regular : RegularStatement (Y := Y) := by
  intro μ ν _ _ hAC q hq hq1 hI hM
  apply add_finiteness μ ν hAC hq hq1
  simpa only [reverseKL, multiplier, RarePhysicalMultiplier.multiplier, sub_zero, div_one] using
    RareExcursionLiteralKL.regular_emission_only μ ν hAC hq hq1
      (by simpa only [multiplier, RarePhysicalMultiplier.multiplier, sub_zero, div_one] using hI)
      (by simpa only [multiplier, RarePhysicalMultiplier.multiplier, sub_zero, div_one] using hM)

theorem reverse_entropy_critical : CriticalStatement (Y := Y) := by
  intro μ ν _ _ hAC q hq hq1 hroot
  obtain ⟨hI, hM, hna, hL⟩ := hroot
  apply add_finiteness μ ν hAC hq hq1
  simpa only [reverseKL, tiltMean, delta, perpetuity, multiplier, RarePhysicalMultiplier.multiplier,
    ExcursionPerpetuityAtRoot.perpetuity, ExcursionIncrement.inc, sub_zero, div_one] using
    RareExcursionLiteralKL.critical_emission_only μ ν hAC hq hq1
      (by simpa only [multiplier, RarePhysicalMultiplier.multiplier, sub_zero, div_one] using hI)
      (by simpa only [multiplier, RarePhysicalMultiplier.multiplier, sub_zero, div_one] using hM)
      (by simpa only [multiplier, RarePhysicalMultiplier.multiplier, sub_zero, div_one] using hna)
      (by simpa only [multiplier, RarePhysicalMultiplier.multiplier, sub_zero, div_one] using hL)

theorem reverse_entropy_heavy : HeavyStatement (Y := Y) := by
  intro μ ν _ _ hAC q hq hq1 k hk1 hk2 hroot
  obtain ⟨hI, hM, hna, hL⟩ := hroot
  apply add_finiteness μ ν hAC hq hq1
  simpa only [reverseKL, tiltMean, delta, perpetuity, multiplier, RarePhysicalMultiplier.multiplier,
    ExcursionPerpetuityAtRoot.perpetuity, ExcursionIncrement.inc, sub_zero, div_one] using
    RareExcursionLiteralKL.heavy_emission_only μ ν hAC hq hq1 hk1 hk2
      (by simpa only [multiplier, RarePhysicalMultiplier.multiplier, sub_zero, div_one] using hI)
      (by simpa only [multiplier, RarePhysicalMultiplier.multiplier, sub_zero, div_one] using hM)
      (by simpa only [multiplier, RarePhysicalMultiplier.multiplier, sub_zero, div_one] using hna)
      (by simpa only [multiplier, RarePhysicalMultiplier.multiplier, sub_zero, div_one] using hL)

end RareExcursionKLPublished
