module

public import RareFullShellTiltLaplace
public import RareRawHeavyPointCompare

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareSequenceComparison RareStationaryStripBounds RareCutoffCompound
open RareCompactExperiment RareFiniteCharacteristicGrid RareBlockCharacteristic
open ExcursionPerpetuityAtRoot

-- Bounded elaboration for the actual heavy coefficient and process-space specialization.
set_option maxHeartbeats 950000 in
theorem original_heavy_poisson_experiment {Y : Type*} [MeasurableSpace Y]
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
    ∃ L : ℝ → Measure ℝ → ℝ,
      (∀ h ∈ Icc 0 H, Measurable (L h)) ∧ (∀ h m, 0 ≤ L h m) ∧
      (∀ h ∈ Icc 0 H, IsProbabilityMeasure
        (RareGridComparison.reweight ((fullTape κ R).map shellPointProcess) (L h))) ∧
      (∀ h ∈ Icc 0 H, ∀ (f : ℝ → ℝ), Measurable f → (∀ x, 0 ≤ f x) →
        ∀ k : ℕ, (∀ x ≤ delta k, f x = 0) →
        (∫ m, observedLaplace f m ∂(RareGridComparison.reweight
          ((fullTape κ R).map shellPointProcess) (L h))) =
          Real.exp (∫ x, (Real.exp (-f x)-1) ∂(RarePoissonIntensity.intensity κ R).withDensity
            (fun x => ENNReal.ofReal (1+h*x)))) ∧
            ∀ δ > 0, ∀ᶠ a in 𝓝[>] (0:ℝ),
        compare (originalObservationLaw μ ν q a (n a))
          (fun h => RareGridComparison.reweight ((fullTape κ R).map shellPointProcess) (L h))
          (Icc 0 H) δ := by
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
  obtain ⟨g,mg,ig,ug,lg,cg,hc⟩ :=
    original_heavy_compensated_shell_experiment μ ν r mr ir hr h1 hν y₀ n hq hq1 hH hk1 hk2 hτ
      hkI hroot hna hm hT
  obtain ⟨L,mL,pL,eL,hL⟩ :=
    heavy_point_compare_from_shell_limit μ ν q n hq.le hq1 hk1 hk2 hR g ig ug lg hc
  let : IsProbabilityMeasure (fullTape κ R) := fullTape_probability hk0 hR
  have em (h : ℝ) (hh : h ∈ Icc 0 H) :
      RareGridComparison.reweight ((fullTape κ R).map shellPointProcess) (L h) =
      (RareGridComparison.reweight (fullTape κ R) (fun w => Real.exp (g h w))).map shellPointProcess := by
    unfold RareGridComparison.reweight
    rw [← RareDensityLift.map_density_comp ⟨measurable_shellPointProcess,rfl⟩ _
      (mL h hh).ennreal_ofReal]
    apply congrArg (Measure.map shellPointProcess)
    exact withDensity_congr_ae ((eL h hh).symm.fun_comp ENNReal.ofReal)
  refine ⟨L,mL,pL,?_,?_,hL⟩
  · intro h hh
    have hP := RareGridComparison.reweight_prob (fullTape κ R) (fun w => Real.exp (g h w))
      (ig h hh) (fun _ => (Real.exp_pos _).le) (ug h hh)
    rw [em h hh]
    exact (Measure.isProbabilityMeasure_map_iff measurable_shellPointProcess.aemeasurable).2 hP
  · intro h hh f hf hp k hz
    rw [em h hh]
    exact observed_point_process_tilt_window hk1 hk2 hR hh.1 f hf hp k hz _ (mg h hh).exp
      (fun _ => Real.exp_nonneg _) (ig h hh) (lg h hh)

end RarePhysicalFamilyApprox
