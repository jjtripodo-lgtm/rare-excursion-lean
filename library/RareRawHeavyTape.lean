module

public import RareRawHeavyAssembly
public import RarePoissonLikelihoodJoin
public import ExcursionHeadlineConstants

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareSequenceComparison RareStationaryStripBounds RareCutoffCompound
open RareCompactExperiment RareFiniteCharacteristicGrid RareBlockCharacteristic
open ExcursionPerpetuityAtRoot

-- Bounded elaboration for the actual heavy coefficient and process-space specialization.
set_option maxHeartbeats 950000 in
theorem raw_heavy_from_finite_shells {Y : Type*} [MeasurableSpace Y]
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
    (hf : ∀ R > 0,
      (∀ h ∈ Icc 0 H, ∀ n, (fullTape κ R).map (shellCutoff κ R h (n+1)) =
        levyLogLaw κ R h (delta n)) ∧
      (∀ (k : ℕ) (h : Fin k → ℝ), (∀ j, h j ∈ Icc 0 H) → ∀ (t : Grid k) n,
        charFun ((fullTape κ R).map (logGrid (fun j => shellCutoff κ R (h j) (n+1)))) t =
          Complex.exp (∫ x, test t.ofLp h x ∂levyCut κ R (delta n)))) :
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
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A := multiplier q r
  let Δ := ∫ w, ExcursionIncrement.inc κ (perpetuity A w-1) ∂P
  let M := ∫ w, (A 0 w)^κ*Real.log (A 0 w) ∂P
  let R := τ * (((1-q)/q)^κ*Δ^2/M)
  have hk0 : 0 < κ := zero_lt_one.trans hk1
  obtain ⟨mA,iA,nA,hd,hma,_⟩ := original_tape_input μ r mr hr ir h1 hq hq1
  have hne : ¬ A 0 =ᵐ[P] fun _ => (1:ℝ) := by
    intro e
    have h := hma 0
    have E : (fun w => ENNReal.ofReal (multiplier q r 0 w)) =ᵐ[P] (fun _ => (1:ℝ≥0∞)) := by
      filter_upwards [e] with w ew
      change multiplier q r 0 w = 1 at ew
      rw [ew,ENNReal.ofReal_one]
    rw [lintegral_congr_ae E] at h
    have he := congrArg ENNReal.toReal h
    simp [ENNReal.toReal_ofReal hq.le] at he
    linarith
  have hdP : 0 < Δ := (ExcursionHeadlineConstants.delta_positive P A mA nA iA hd hne hk0 hkI hroot).2
  have hMP : 0 < M := (ExcursionHeadlineConstants.actual_tilted_mean P A (mA 0) (nA 0)
    hne hk0 hkI hroot).1 hm
  have hR : 0 < R := mul_pos hτ (div_pos (mul_pos
    (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hq1) hq) _) (sq_pos_of_pos hdP)) hMP)
  obtain ⟨g,mg,ig,ug,lg,cg⟩ :=
    common_heavy_from_finite hk1 hk2 hR hH.le (hf R hR).1 (hf R hR).2
  refine ⟨g,mg,ig,ug,lg,cg,?_⟩
  let : IsProbabilityMeasure (fullTape κ R) := fullTape_probability hk0 hR
  apply raw_heavy_of_limit_experiment μ ν r mr ir hr h1 hν y₀ n hq hq1 hH hk1 hk2
    hne hkI hroot hna hm hT (fullTape κ R) g mg ig ug
  dsimp only
  intro k h hh t
  simpa only [R,smul_smul] using cg k h hh t

end RarePhysicalFamilyApprox
