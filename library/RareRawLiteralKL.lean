module

public import ExcursionGeneralLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareRawRN

variable {Y : Type*} [MeasurableSpace Y]

/-- Identification with Mathlib's KL, not merely a finite-word integrand bearing the same name. -/
theorem raw_reverse_kl_eq (a q : ℝ) (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ν ≪ μ)
    (ha : 0 ≤ a) (ha1 : a < 1) (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    let Q := nullWord μ n
    let P := observedWord (transition a q) μ ν (stationary a q) n
    (InformationTheory.klDiv Q P).toReal = ∫ w, -Real.log ((P.rnDeriv Q w).toReal) ∂Q := by
  dsimp only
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
  have hI : Integrable (llr Q P) Q :=
    (log_rn_integrable a q μ ν h ha ha1 hq hq1 n).neg.congr hgn
  change (InformationTheory.klDiv Q P).toReal = _
  rw [InformationTheory.toReal_klDiv hQP hI,
    integral_congr_ae hgn.symm]
  simp [P,Q]

end RareRawRN
