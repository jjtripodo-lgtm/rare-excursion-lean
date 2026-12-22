module

public import RareRawHeavyPoissonExperiment
public import RareRawHeavyBracketRisk

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareSequenceComparison RareStationaryStripBounds RareCutoffCompound
open RareCompactExperiment RareFiniteCharacteristicGrid RareBlockCharacteristic
open ExcursionPerpetuityAtRoot RareRandomizedRiskTransfer RareBlockBudgets
theorem original_observed_poisson_bracket_risk {Y : Type*} [MeasurableSpace Y]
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
    {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ H)
    (hT : Tendsto (fun a => (n a:ℝ)*a^κ) (𝓝[>] (0:ℝ)) (𝓝 τ))
    :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let A := multiplier q r
    let Δ := ∫ w, ExcursionIncrement.inc κ (perpetuity A w-1) ∂P
    let M := ∫ w, (A 0 w)^κ*Real.log (A 0 w) ∂P
    let R := τ * (((1-q)/q)^κ*Δ^2/M)
    let Q := (fullTape κ R).map shellPointProcess
    (∀ (f : ℝ → ℝ), Measurable f → (∀ x, 0 ≤ f x) →
      ∀ k : ℕ, (∀ x ≤ delta k, f x = 0) →
      (∫ m, observedLaplace f m ∂Q) =
        Real.exp (∫ x, (Real.exp (-f x)-1) ∂RarePoissonIntensity.intensity κ R)) ∧
    ∃ L : Measure ℝ → ℝ, Measurable L ∧ (∀ m, 0 ≤ L m) ∧
      Integrable L Q ∧ (∫ m, L m ∂Q) = 1 ∧
      (∀ (f : ℝ → ℝ), Measurable f → (∀ x, 0 ≤ f x) →
        ∀ k : ℕ, (∀ x ≤ delta k, f x = 0) →
        (∫ m, observedLaplace f m ∂(RareGridComparison.reweight Q L)) =
          Real.exp (∫ x, (Real.exp (-f x)-1) ∂(RarePoissonIntensity.intensity κ R).withDensity
            (fun x => ENNReal.ofReal (1+b*x)))) ∧
      Tendsto (fun a => value (originalObservationLaw μ ν q a (n a) 0)
        (fun t : Icc b c => originalObservationLaw μ ν q a (n a) t)) (𝓝[>] (0:ℝ))
        (𝓝 (∫ m, min 1 (L m) ∂Q)) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A := multiplier q r
  let Δ := ∫ w, ExcursionIncrement.inc κ (perpetuity A w-1) ∂P
  let M := ∫ w, (A 0 w)^κ*Real.log (A 0 w) ∂P
  let R := τ * (((1-q)/q)^κ*Δ^2/M)
  have hk0 : 0 < κ := zero_lt_one.trans hk1
  obtain ⟨mA,iA,nA,hd,hma,_⟩ := original_tape_input μ r mr hr ir h1 hq hq1
  have IA (j : ℕ) : Integrable (A j) P :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).integrable_comp
      (mr.const_mul q).aestronglyMeasurable).2 (ir.const_mul q)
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

  obtain ⟨g,mg,ig,g1,lg,hrisk⟩ := original_heavy_shell_bracket_risk_limit μ ν r mr ir hr h1 hν
    y₀ n hq hq1 hH hk1 hk2 hτ hkI hroot hna hm hb hbc hc hT
  obtain ⟨L,mL,pL,eL⟩ := point_factors_infinite hk1 hk2 hR g ig lg
  have hB : b∈Icc 0 H := ⟨hb.le,hbc.trans hc⟩
  let Q := (fullTape κ R).map shellPointProcess
  have hfac := eL b hB
  have hI : Integrable (L b) Q :=
    (integrable_map_measure (mL b hB).aestronglyMeasurable measurable_shellPointProcess.aemeasurable).2
      ((ig b hB).congr hfac)
  have hMean : (∫ m, L b m ∂Q) = 1 := by
    rw [integral_map measurable_shellPointProcess.aemeasurable (mL b hB).aestronglyMeasurable]
    exact (integral_congr_ae hfac.symm).trans (g1 b hB)
  have hMap : RareGridComparison.reweight Q (L b) =
      (RareGridComparison.reweight (fullTape κ R) (fun w => Real.exp (g b w))).map shellPointProcess := by
    unfold Q RareGridComparison.reweight
    rw [← RareDensityLift.map_density_comp ⟨measurable_shellPointProcess,rfl⟩ _ (mL b hB).ennreal_ofReal]
    exact congrArg (Measure.map shellPointProcess)
      (withDensity_congr_ae (hfac.symm.fun_comp ENNReal.ofReal))
  refine ⟨?_, L b,mL b hB,pL b,hI,hMean,?_,?_⟩
  · intro f hf hf0 k hz
    rw [integral_map measurable_shellPointProcess.aemeasurable (observedLaplace_measurable f hf).aestronglyMeasurable]
    have hEq := integral_congr_ae (point_observed_laplace hk0 hR f hf0 k hz).symm
    have hfi := tilted_kernel_integrable_on_window hk1 hR (h := 0) le_rfl f hf hf0 k hz
    exact hEq.trans (full_shell_laplace hk0 hR f hf hf0 (hfi.congr (ae_of_all _ fun x => by simp [RareCutoffCompound.tiltedLaplaceKernel])))
  · intro f hf hf0 k hz
    rw [hMap]
    exact observed_point_process_tilt_window hk1 hk2 hR hb.le f hf hf0 k hz _ (mg b hB).exp
      (fun _ => Real.exp_nonneg _) (ig b hB) (lg b hB)
  · have he : (∫ m, min 1 (L b m) ∂Q) =
        ∫ w, min 1 (Real.exp (g b w)) ∂fullTape κ R := by
      unfold Q
      rw [integral_map measurable_shellPointProcess.aemeasurable
        (measurable_const.min (mL b hB)).aestronglyMeasurable]
      exact integral_congr_ae (hfac.symm.fun_comp (min 1))
    rwa [he]

end RarePhysicalFamilyApprox
