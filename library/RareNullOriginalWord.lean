module

public import RareRawExperimentChain

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace RarePhysicalFamilyApprox
open RareRawRN RareRawPathLaw RareWordCoordinates

theorem zero_entry_rawWord {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y)
    (q : ℝ) (n : ℕ) :
    rawWord (transition 0 q) μ ν n false = nullWord μ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rawWord,nullWord,transition,ih]; rfl

theorem zero_entry_observedWord {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y)
    {q : ℝ} (hq : q<1) (n : ℕ) :
    observedWord (transition 0 q) μ ν (stationary 0 q) n = nullWord μ n := by
  have h : (1:ℝ)-q ≠ 0 := (sub_pos.mpr hq).ne'
  simp [observedWord,stationary,h,zero_entry_rawWord]

theorem null_originalObservation {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] {q : ℝ} (hq : q<1) (a : ℝ) (n : ℕ) :
    originalObservationLaw μ ν q a n 0 = Measure.pi (fun _ : Fin n => μ) := by
  rw [originalObservationLaw,zero_mul,zero_entry_observedWord μ ν hq]
  exact (nullCoordinates μ n).map_eq

end RarePhysicalFamilyApprox
