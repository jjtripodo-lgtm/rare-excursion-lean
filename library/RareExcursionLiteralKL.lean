module

public import RareRawRegularEntropy
public import RareRawCriticalEmission
public import RareRawHeavyEntropy
public import RareRawLiteralKL

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace RareExcursionLiteralKL
open RareRawRN RarePhysicalMultiplier
variable {Y : Type*} [MeasurableSpace Y]

/-- The actual finite-record reverse KL is finite, so its real conversion is faithful. -/
theorem finite_word_reverse_kl (a q : ℝ) (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ν ≪ μ)
    (ha : 0 ≤ a) (ha1 : a < 1) (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    InformationTheory.klDiv (nullWord μ n)
      (observedWord (transition a q) μ ν (stationary a q) n) ≠ ∞ := by
  let Q := nullWord μ n
  let P := observedWord (transition a q) μ ν (stationary a q) n
  let _ : IsProbabilityMeasure Q := null_probability μ n
  let _ : IsProbabilityMeasure P := geometric_hmm_probability a q μ ν ha ha1.le hq hq1 n
  have hQP : Q ≪ P := geometric_hmm_reverse_ac a q μ ν h ha ha1 hq1 n
  have hgn : (fun w => -Real.log ((P.rnDeriv Q w).toReal)) =ᵐ[Q] llr Q P := by
    filter_upwards [neg_llr hQP] with w hw
    change -llr Q P w = llr P Q w at hw
    change -llr P Q w = llr Q P w
    linarith
  exact InformationTheory.klDiv_ne_top hQP
    ((log_rn_integrable a q μ ν h ha ha1 hq hq1 n).neg.congr hgn)


theorem regular_emission_only (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hAC : ν ≪ μ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hAi₂ : Integrable (fun y => (multiplier 0 q μ ν y)^2) μ)
    (hM₂ : (∫ y, (multiplier 0 q μ ν y)^2 ∂μ) < 1) :
    let m₂ := ∫ y, (multiplier 0 q μ ν y)^2 ∂μ
    ∃ d : ℝ → ℝ, (∀ a ≥ 0, a ≤ q → a+q < 1 →
      Tendsto (fun n : ℕ =>
        let Q := nullWord μ n
        let P := observedWord (transition a q) μ ν (stationary a q) n
        (InformationTheory.klDiv Q P).toReal/(n:ℝ))
        atTop (𝓝 (d a)) ∧ (2*a ≤ 1-q → ∀ n : ℕ,
        let Q := nullWord μ n
        let P := observedWord (transition a q) μ ν (stationary a q) n
        |(InformationTheory.klDiv Q P).toReal-(n:ℝ)*d a| ≤ 19*a/(1-q))) ∧
      Tendsto (fun a => d a/a^2) (𝓝[>] (0:ℝ))
        (𝓝 ((1+q)*(m₂-q^2)/(2*q^2*(1-q)*(1-m₂)))) := by
  dsimp only
  obtain ⟨d, hd, hlim⟩ := RareEntropyRegular.regular_emission_only μ ν hAC hq hq1 hAi₂ hM₂
  refine ⟨d, ?_, hlim⟩
  intro a ha haq hsub
  have ha1 : a < 1 := by linarith
  simpa only [raw_reverse_kl_eq a q μ ν hAC ha ha1 hq.le hq1] using hd a ha haq hsub


theorem critical_emission_only (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hAC : ν ≪ μ)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hki : Integrable (fun y => (multiplier 0 q μ ν y)^(2:ℝ)) μ)
    (hroot : (∫ y, (multiplier 0 q μ ν y)^(2:ℝ) ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ y ∂μ, 0 < multiplier 0 q μ ν y →
        Real.log (multiplier 0 q μ ν y) ∈ AddSubgroup.zmultiples c))
    (hL : Integrable (fun y => (multiplier 0 q μ ν y)^(2:ℝ) * Real.log (multiplier 0 q μ ν y)) μ) :
    let muInf : Measure (ℕ → Y) := Measure.infinitePi (fun (_ : ℕ) => μ)
    let A (i : ℕ) (w : ℕ → Y) := multiplier 0 q μ ν (w i)
    let Δ := ∫ w, ExcursionIncrement.inc 2 (ExcursionPerpetuityAtRoot.perpetuity A w-1) ∂muInf
    let M := ∫ y, (multiplier 0 q μ ν y)^(2:ℝ) * Real.log (multiplier 0 q μ ν y) ∂μ
    let C := (1-q)/q
    ∃ d : ℝ → ℝ, (∀ a ≥ 0, a ≤ q → a+q < 1 →
      Tendsto (fun n : ℕ =>
        let Q := nullWord μ n
        let P := observedWord (transition a q) μ ν (stationary a q) n
        (InformationTheory.klDiv Q P).toReal/(n:ℝ))
        atTop (𝓝 (d a)) ∧ (2*a ≤ 1-q → ∀ n : ℕ,
        let Q := nullWord μ n
        let P := observedWord (transition a q) μ ν (stationary a q) n
        |(InformationTheory.klDiv Q P).toReal-(n:ℝ)*d a| ≤ 19*a/(1-q))) ∧
      Tendsto (fun a => d a/(a^2 * Real.log a⁻¹)) (𝓝[>] (0:ℝ)) (𝓝 (C^2*Δ^2/(2*M))) := by
  dsimp only
  obtain ⟨d, hd, hlim⟩ := RareEntropyCriticalEmission.critical_emission_only μ ν hAC hq hq1 hki hroot hna hL
  refine ⟨d, ?_, hlim⟩
  intro a ha haq hsub
  have ha1 : a < 1 := by linarith
  simpa only [raw_reverse_kl_eq a q μ ν hAC ha ha1 hq.le hq1] using hd a ha haq hsub


theorem heavy_emission_only (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hAC : ν ≪ μ)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {k : ℝ} (hk1 : 1 < k) (hk2 : k < 2)
    (hki : Integrable (fun y => (multiplier 0 q μ ν y)^k) μ)
    (hroot : (∫ y, (multiplier 0 q μ ν y)^k ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ y ∂μ, 0 < multiplier 0 q μ ν y →
        Real.log (multiplier 0 q μ ν y) ∈ AddSubgroup.zmultiples c))
    (hL : Integrable (fun y => (multiplier 0 q μ ν y)^k * Real.log (multiplier 0 q μ ν y)) μ) :
    let muInf : Measure (ℕ → Y) := Measure.infinitePi (fun (_ : ℕ) => μ)
    let A (i : ℕ) (w : ℕ → Y) := multiplier 0 q μ ν (w i)
    let Δ := ∫ w, ExcursionIncrement.inc k (ExcursionPerpetuityAtRoot.perpetuity A w-1) ∂muInf
    let M := ∫ y, (multiplier 0 q μ ν y)^k * Real.log (multiplier 0 q μ ν y) ∂μ
    let C := (1-q)/q
    ∃ d : ℝ → ℝ, (∀ a ≥ 0, a ≤ q → a+q < 1 →
      Tendsto (fun n : ℕ =>
        let Q := nullWord μ n
        let P := observedWord (transition a q) μ ν (stationary a q) n
        (InformationTheory.klDiv Q P).toReal/(n:ℝ))
        atTop (𝓝 (d a)) ∧ (2*a ≤ 1-q → ∀ n : ℕ,
        let Q := nullWord μ n
        let P := observedWord (transition a q) μ ν (stationary a q) n
        |(InformationTheory.klDiv Q P).toReal-(n:ℝ)*d a| ≤ 19*a/(1-q))) ∧
      Tendsto (fun a => d a/a^k) (𝓝[>] (0:ℝ)) (𝓝 (-(Real.pi/Real.sin (Real.pi*k))*C^k*Δ^2/(k*M))) := by
  dsimp only
  obtain ⟨d, hd, hlim⟩ := RareEntropyHeavy.heavy_emission_only μ ν hAC hq hq1 hk1 hk2 hki hroot hna hL
  refine ⟨d, ?_, hlim⟩
  intro a ha haq hsub
  have ha1 : a < 1 := by linarith
  simpa only [raw_reverse_kl_eq a q μ ν hAC ha ha1 hq.le hq1] using hd a ha haq hsub


end RareExcursionLiteralKL
