module

public import RareRawHeavyTape
public import RareActualShellGrid

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareSequenceComparison RareStationaryStripBounds RareCutoffCompound
open RareCompactExperiment RareFiniteCharacteristicGrid RareBlockCharacteristic
open ExcursionPerpetuityAtRoot

-- Bounded elaboration for the actual heavy coefficient and process-space specialization.
set_option maxHeartbeats 950000 in
theorem original_heavy_compensated_shell_experiment {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) (n : ℝ → ℕ) {q H κ τ : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0<H) (hk1 : 1<κ) (hk2 : κ<2) (hτ : 0 < τ)
    (hkI : Integrable (fun w => (multiplier q r 0 w)^κ) (Measure.infinitePi (fun _ : ℕ => μ)))
    (hroot : (∫ w, (multiplier q r 0 w)^κ ∂Measure.infinitePi (fun _ : ℕ => μ))=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ),
      0 < multiplier q r 0 w → Real.log (multiplier q r 0 w) ∈ AddSubgroup.zmultiples b))
    (hm : Integrable (fun w => (multiplier q r 0 w)^κ*Real.log (multiplier q r 0 w))
      (Measure.infinitePi (fun _ : ℕ => μ)))
    (hT : Tendsto (fun a => (n a:ℝ)*a^κ) (𝓝[>] (0:ℝ)) (𝓝 τ))
    :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let A := multiplier q r
    let Δ := ∫ w, ExcursionIncrement.inc κ (perpetuity A w-1) ∂P
    let M := ∫ w, (A 0 w)^κ*Real.log (A 0 w) ∂P
    let R := τ * (((1-q)/q)^κ*Δ^2/M)
    ∃ g : ℝ → (ℕ → CountMarks ℝ) → ℝ,
      (∀ h ∈ Icc 0 H, Measurable (g h)) ∧
      (∀ h ∈ Icc 0 H, Integrable (fun w => Real.exp (g h w)) (fullTape κ R)) ∧
      (∀ h ∈ Icc 0 H, (∫ w, Real.exp (g h w) ∂fullTape κ R)=1) ∧
      (∀ h ∈ Icc 0 H, Tendsto
        (fun k => ∫ w, |Real.exp (shellCutoff κ R h k w)-Real.exp (g h w)| ∂fullTape κ R)
        atTop (𝓝 0)) ∧
      (∀ (k : ℕ) (h : Fin k → ℝ), (∀ j, h j ∈ Icc 0 H) → ∀ t : Grid k,
        charFun ((fullTape κ R).map (logGrid (fun j => g (h j)))) t =
          Complex.exp (R • (∫ x in Ioi (0:ℝ), x^(-1-κ) • test t.ofLp h x))) ∧
      (∀ δ > 0, ∀ᶠ a in 𝓝[>] (0:ℝ),
        compare (originalObservationLaw μ ν q a (n a))
          (fun h => RareGridComparison.reweight (fullTape κ R) (fun w => Real.exp (g h w)))
          (Icc 0 H) δ) := by
  apply raw_heavy_from_finite_shells μ ν r mr ir hr h1 hν y₀ n hq hq1 hH hk1 hk2 hτ
    hkI hroot hna hm hT
  intro R hR
  constructor
  · intro h hh k
    exact physical_cutoff_law hk1 hk2 hR hh.1 k
  · intro k h hh t m
    exact physical_grid_cutoff hk1 hk2 hR h (fun j => (hh j).1) t m

end RarePhysicalFamilyApprox
