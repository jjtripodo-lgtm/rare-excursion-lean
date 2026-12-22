module

public import RareRawAnyHGaussianEndpoints
public import RareRawGaussianRisk
public import RareGaussianCoefficientPositive
public import RareNullOriginalWord

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareSequenceComparison RareStationaryStripBounds RareRawStationaryBlock
open RareGaussianProductGrid ExcursionPerpetuityAtRoot
open RareRandomizedRiskTransfer RareGaussianRisk

-- Bounded elaboration for the finite-variance theorem on the original observations.
set_option maxHeartbeats 850000 in
theorem original_regular_gaussian_minimax {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y,r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (hneq : ν ≠ μ)
    (y₀ : Y) {q H : ℝ} (n : ℝ → ℕ) (hq : 0<q) (hq1 : q<1) (hH : 0≤H) {b c₁ : ℝ} (hb : 0 < b) (hbc : b ≤ c₁) (hcH : c₁ ≤ H)
    (hi₂ : Integrable (fun y => (q*r y)^2) μ) (hm₂ : (∫ y, (q*r y)^2 ∂μ)<1)
    {τ : ℝ} (hτ : 0 < τ)
    (hT : Tendsto (fun a => (n a:ℝ)*a^2) (𝓝[>] (0:ℝ)) (𝓝 τ)) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let A := multiplier q r
    let c := (1-q)/q
    let B := ∫ w, (Z c 0 (fun j => A j w)-1)^2 ∂P
    let v : ℝ≥0 := ⟨2*(τ*(B*(q/(1-q)+1/2))), by
      have _hB : 0 ≤ B := integral_nonneg (fun _ => sq_nonneg _)
      positivity⟩
    Tendsto (fun a => value (Measure.pi (fun _ : Fin (n a) => μ))
      (fun t : Icc b c₁ => originalObservationLaw μ ν q a (n a) t)) (𝓝[>] (0:ℝ))
        (𝓝 (2 * normalTail (b * Real.sqrt (v:ℝ) / 2))) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A := multiplier q r
  obtain ⟨mA,iA,nA,hd,hm,_⟩ := original_tape_input μ r mr hr ir h1 hq hq1
  let f (w : ℕ → Y) := w 0
  have mp : MeasurePreserving f P μ := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0
  have hia : Integrable (fun w => (A 0 w)^(2:ℝ)) P := by
    simp_rw [Real.rpow_two]
    exact mp.integrable_comp_of_integrable hi₂
  have hma : (∫ w, (A 0 w)^(2:ℝ) ∂P)<1 := by
    simp_rw [Real.rpow_two]
    have mg : Measurable (fun y : Y => (q*r y)^2) := ((mr.const_mul q).pow_const 2)
    change (∫ w, (q*r (f w))^2 ∂P) < 1
    rw [← integral_map mp.measurable.aemeasurable mg.aestronglyMeasurable,mp.map_eq]
    exact hm₂
  have hac : ν ≪ μ := hν ▸ withDensity_absolutelyContinuous μ _
  have haer : ν.rnDeriv μ =ᵐ[μ] (fun y => ENNReal.ofReal (r y)) := by
    rw [← hν]
    exact Measure.rnDeriv_withDensity _ mr.ennreal_ofReal
  have eA : P.map (A 0) = μ.map (RarePhysicalMultiplier.multiplier 0 q μ ν) := by
    rw [show A 0 = (fun y => q*r y) ∘ f from rfl,
      ← Measure.map_map (mr.const_mul q) mp.measurable,mp.map_eq]
    apply Measure.map_congr
    filter_upwards [haer] with y hy
    rw [RarePhysicalMultiplier.multiplier,hy,ENNReal.toReal_ofReal (hr y)]
    ring
  have hQ : (∫ w, A 0 w ∂P) = q := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (nA 0)),hm,ENNReal.toReal_ofReal hq.le]
    exact (mA 0).aestronglyMeasurable
  have hvp := RareGaussianCoefficientPositive.regular_actual_score_pos P A mA nA hd iA
    μ ν hac hneq hq hq1 hτ eA (tape_integrable_multiplier μ r ir q 0)
    (by simpa only [Real.rpow_two] using hia) hQ (by simpa only [Real.rpow_two] using hma)
  dsimp only at hvp
  let B := ∫ w, (Z ((1-q)/q) 0 (fun j => A j w)-1)^2 ∂P
  have he : 2*(τ*(B*(q/(1-q)+1/2))) = τ*((1+q)/(1-q))*B := by
    field_simp [sub_ne_zero.mpr hq1.ne']
    ring
  have hvn : 0 < 2*(τ*(B*(q/(1-q)+1/2))) := he.symm ▸ hvp
  have hg := original_regular_gaussian_anyH μ ν r mr ir hr h1 hν y₀ n hq hq1 hH hi₂ hm₂ hτ.le hT
  dsimp only at hg
  have hh := raw_gaussian_bracket_risk_limit μ ν hq.le hq1 n _ (by
    intro e
    have e' := congrArg NNReal.toReal e
    exact (ne_of_gt hvn) e') hb hbc hcH hg
  simpa only [null_originalObservation μ ν hq1] using hh

-- Bounded elaboration for the critical theorem on the original observations.
set_option maxHeartbeats 850000 in
theorem original_critical_gaussian_minimax {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y,r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) {q H : ℝ} (n : ℝ → ℕ) (hq : 0<q) (hq1 : q<1) (hH : 0≤H) {b c₁ : ℝ} (hb : 0 < b) (hbc : b ≤ c₁) (hcH : c₁ ≤ H)
    (hki : let P := Measure.infinitePi (fun _ : ℕ => μ)
      Integrable (fun w => (multiplier q r 0 w)^(2:ℝ)) P)
    (hk : (∫ w, (multiplier q r 0 w)^(2:ℝ) ∂Measure.infinitePi (fun _ : ℕ => μ))=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ),
      0 < multiplier q r 0 w → Real.log (multiplier q r 0 w) ∈ AddSubgroup.zmultiples b))
    (hμ : Integrable (fun w => (multiplier q r 0 w)^(2:ℝ)*Real.log (multiplier q r 0 w))
      (Measure.infinitePi (fun _ : ℕ => μ)))
    {τ : ℝ} (hτ : 0 < τ)
    (hT : Tendsto (fun a => (n a:ℝ)*RareCriticalInnovation.ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ)) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let A := multiplier q r
    let c := (1-q)/q
    let Δ := ∫ w, ExcursionIncrement.inc 2 (perpetuity A w-1) ∂P
    let M := ∫ w, (A 0 w)^(2:ℝ)*Real.log (A 0 w) ∂P
    let v : ℝ≥0 := ⟨2*(τ*((c^(2:ℝ)*Δ^2)/(2*M))), by
      have _hc : 0 ≤ c := div_nonneg (by linarith) hq.le
      obtain ⟨mA,_,nA,_,hm,_⟩ := original_tape_input μ r mr hr ir h1 hq hq1
      have hqa : (∫ w, A 0 w ∂P)=q := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (nA 0)),
          hm, ENNReal.toReal_ofReal hq.le]
        exact (mA 0).aestronglyMeasurable
      have _hm : 0 ≤ M := (critical_log_slope_positive P (A 0) (nA 0)
        (tape_integrable_multiplier μ r ir q 0) hki hμ hq1 hqa hk).le
      positivity⟩
    Tendsto (fun a => value (Measure.pi (fun _ : Fin (n a) => μ))
      (fun t : Icc b c₁ => originalObservationLaw μ ν q a (n a) t)) (𝓝[>] (0:ℝ))
        (𝓝 (2 * normalTail (b * Real.sqrt (v:ℝ) / 2))) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A := multiplier q r
  obtain ⟨mA,iA,nA,hd,hm,_⟩ := original_tape_input μ r mr hr ir h1 hq hq1
  have hQ : (∫ w, A 0 w ∂P) = q := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (nA 0)),hm,ENNReal.toReal_ofReal hq.le]
    exact (mA 0).aestronglyMeasurable
  have hvp := RareGaussianCoefficientPositive.critical_actual_pos P A mA nA hd iA
    hq hq1 hτ hQ hki hk hμ
  dsimp only at hvp
  have hg := original_critical_gaussian_anyH μ ν r mr ir hr h1 hν y₀ n hq hq1 hH hki hk hna hμ hτ.le hT
  dsimp only at hg
  have hh := raw_gaussian_bracket_risk_limit μ ν hq.le hq1 n _ (by
    intro e
    have e' := congrArg NNReal.toReal e
    exact (ne_of_gt hvp) e') hb hbc hcH hg
  simpa only [null_originalObservation μ ν hq1] using hh

end RarePhysicalFamilyApprox
