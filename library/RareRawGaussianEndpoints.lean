module

public import RareRawGaussianAssembly
public import RareGaussianKernelRightLimit
public import RareGaussianCriticalRetained

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareSequenceComparison RareStationaryStripBounds RareRawStationaryBlock
open RareGaussianProductGrid ExcursionPerpetuityAtRoot

theorem tape_integrable_multiplier {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (ir : Integrable r μ)
    (q : ℝ) (i : ℕ) :
    Integrable (multiplier q r i) (Measure.infinitePi (fun _ : ℕ => μ)) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).integrable_comp_of_integrable
    (ir.const_mul q)

-- Bounded elaboration for the finite-variance theorem on the original observations.
set_option maxHeartbeats 850000 in
theorem original_regular_gaussian {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y,r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) {q : ℝ} (n : ℝ → ℕ) (hq : 0<q) (hq1 : q<1)
    (hi₂ : Integrable (fun y => (q*r y)^2) μ) (hm₂ : (∫ y, (q*r y)^2 ∂μ)<1)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hT : Tendsto (fun a => (n a:ℝ)*a^2) (𝓝[>] (0:ℝ)) (𝓝 τ)) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let A := multiplier q r
    let c := (1-q)/q
    let B := ∫ w, (Z c 0 (fun j => A j w)-1)^2 ∂P
    let v : ℝ≥0 := ⟨2*(τ*(B*(q/(1-q)+1/2))), by
      have _hB : 0 ≤ B := integral_nonneg (fun _ => sq_nonneg _)
      positivity⟩
    ∀ δ > 0, ∀ᶠ a in 𝓝[>] (0:ℝ),
      compare (originalObservationLaw μ ν q a (n a))
        (fun h => gaussianReal ((v:ℝ)*h) v) (Icc 0 1) δ := by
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
  apply raw_gaussian_from_product μ ν r mr ir hr h1 y₀ n hq hq1
  · intro δ hδ
    exact original_regular_compact_block_comparison μ ν r mr ir hr h1 hν y₀ n hq hq1
      zero_le_one hi₂ hm₂ hT hδ
  · exact regular_actual_compact_right_limit P A mA nA hd iA hq hq1 hm
      (tape_integrable_multiplier μ r ir q) hia hma n hτ hT

-- Bounded elaboration for the critical theorem on the original observations.
set_option maxHeartbeats 850000 in
theorem original_critical_gaussian {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y,r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) {q : ℝ} (n : ℝ → ℕ) (hq : 0<q) (hq1 : q<1)
    (hki : let P := Measure.infinitePi (fun _ : ℕ => μ)
      Integrable (fun w => (multiplier q r 0 w)^(2:ℝ)) P)
    (hk : (∫ w, (multiplier q r 0 w)^(2:ℝ) ∂Measure.infinitePi (fun _ : ℕ => μ))=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ),
      0 < multiplier q r 0 w → Real.log (multiplier q r 0 w) ∈ AddSubgroup.zmultiples b))
    (hμ : Integrable (fun w => (multiplier q r 0 w)^(2:ℝ)*Real.log (multiplier q r 0 w))
      (Measure.infinitePi (fun _ : ℕ => μ)))
    {τ : ℝ} (hτ : 0 ≤ τ)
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
    ∀ δ > 0, ∀ᶠ a in 𝓝[>] (0:ℝ),
      compare (originalObservationLaw μ ν q a (n a))
        (fun h => gaussianReal ((v:ℝ)*h) v) (Icc 0 1) δ := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A := multiplier q r
  obtain ⟨mA,iA,nA,hd,hm,_⟩ := original_tape_input μ r mr hr ir h1 hq hq1
  have hne : ¬ A 0 =ᵐ[P] fun _ => (1:ℝ) := by
    intro e
    have h := hm 0
    have E : (fun w => ENNReal.ofReal (multiplier q r 0 w)) =ᵐ[P] (fun _ => (1:ℝ≥0∞)) := by
      filter_upwards [e] with w ew
      change multiplier q r 0 w = 1 at ew
      rw [ew,ENNReal.ofReal_one]
    rw [lintegral_congr_ae E] at h
    have he := congrArg ENNReal.toReal h
    simp [ENNReal.toReal_ofReal hq.le] at he
    linarith
  apply raw_gaussian_from_product μ ν r mr ir hr h1 y₀ n hq hq1
  · intro δ hδ
    exact original_root_compact_block_comparison μ ν r mr ir hr h1 hν y₀ n hq hq1
      zero_le_one (k := 2) (by norm_num) le_rfl hne hki hk hna (by simpa using hT) hδ
  · exact critical_actual_compact_right_limit P A mA nA hd iA hne hq hq1 hm
      (tape_integrable_multiplier μ r ir q) hki hk hna hμ n hτ hT

end RarePhysicalFamilyApprox
