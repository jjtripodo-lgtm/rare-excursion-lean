module

public import RareHeavyActualOverlap
public import RareRawHeavyBracketRisk
public import RareOriginalExtremeRisk
public import RareNullOriginalWord

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareSequenceComparison RareStationaryStripBounds RareCutoffCompound
open RareCompactExperiment RareFiniteCharacteristicGrid RareBlockCharacteristic
open ExcursionPerpetuityAtRoot RareRandomizedRiskTransfer RareBlockBudgets

-- Budget for elaborating the fixed-exposure family and both limiting joins.
set_option maxHeartbeats 1200000 in
theorem original_heavy_extreme_risk {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) (n : ℝ → ℕ) {q H κ : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0<H) (hk1 : 1<κ) (hk2 : κ<2)
    (hkI : Integrable (fun w => (multiplier q r 0 w)^κ) (Measure.infinitePi (fun _ : ℕ => μ)))
    (hroot : (∫ w, (multiplier q r 0 w)^κ ∂Measure.infinitePi (fun _ : ℕ => μ))=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ),
      0 < multiplier q r 0 w → Real.log (multiplier q r 0 w) ∈ AddSubgroup.zmultiples b))
    (hm : Integrable (fun w => (multiplier q r 0 w)^κ*Real.log (multiplier q r 0 w))
      (Measure.infinitePi (fun _ : ℕ => μ)))
    {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ H)
    :
    let ρ := fun a : ℝ => a^κ
    let riskAt := fun a => value (Measure.pi (fun _ : Fin (n a) => μ))
      (fun t : Icc b c => originalObservationLaw μ ν q a (n a) t)
    (Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 0) →
      Tendsto riskAt (𝓝[>] (0:ℝ)) (𝓝 1)) ∧
    (Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) atTop →
      Tendsto riskAt (𝓝[>] (0:ℝ)) (𝓝 0)) := by
  classical
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A := multiplier q r
  let Δ := ∫ w, ExcursionIncrement.inc κ (perpetuity A w-1) ∂P
  let M := ∫ w, (A 0 w)^κ*Real.log (A 0 w) ∂P
  let I := ((1-q)/q)^κ*Δ^2/M
  let ρ := fun a : ℝ => a^κ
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
  have hI : 0 < I := div_pos (mul_pos
    (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hq1) hq) _) (sq_pos_of_pos hdP)) hMP
  have hp : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < ρ a := by
    have hel : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
    exact hel.mono fun _ ha => Real.rpow_pos_of_pos ha _
  have hz : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0:ℝ) κ (.inr hk0.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa [ρ,Real.zero_rpow hk0.ne'] using h
  let Rfix := fun a m => value (Measure.pi (fun _ : Fin m => μ))
    (fun t : Icc b c => originalObservationLaw μ ν q a m t)
  let Q (T : ℝ) := fullTape κ (T*I)
  have hfamily (T : ℝ) (hT : 0 < T) :
      ∃ g : (ℕ → CountMarks ℝ) → ℝ,
        Integrable (fun w => Real.exp (g w)) (Q T) ∧
        (∫ w, Real.exp (g w) ∂Q T) = 1 ∧
        Tendsto (fun k => ∫ w, |Real.exp (shellCutoff κ (T*I) b k w)-Real.exp (g w)| ∂Q T)
          atTop (𝓝 0) ∧
        Tendsto (fun a => Rfix a ⌊T/ρ a⌋₊) (𝓝[>] (0:ℝ))
          (𝓝 (∫ w, min 1 (Real.exp (g w)) ∂Q T)) := by
    have hhT := floor_exposure ρ hp hz hT.le
    obtain ⟨g,_,ig,g1,lg,hl⟩ := original_heavy_shell_bracket_risk_limit
      μ ν r mr ir hr h1 hν y₀ (fun a => ⌊T/ρ a⌋₊) hq hq1 hH hk1 hk2 hT
      hkI hroot hna hm hb hbc hc hhT
    have hbb : b ∈ Icc (0:ℝ) H := ⟨hb.le,hbc.trans hc⟩
    exact ⟨g b, ig b hbb, g1 b hbb, lg b hbb, by
      simpa only [null_originalObservation μ ν hq1] using hl⟩
  let posT (T : ℝ) : ℝ := if 0<T then T else 1
  have hposT (T : ℝ) : 0 < posT T := by
    unfold posT
    split <;> linarith
  let g (T : ℝ) := Classical.choose (hfamily (posT T) (hposT T))
  let QT (T : ℝ) := Q (posT T)
  let f (T : ℝ) (w : ℕ → CountMarks ℝ) := Real.exp (g T w)
  let riskLim (T : ℝ) := ∫ w, min 1 (f T w) ∂QT T
  have hg (T : ℝ) := Classical.choose_spec (hfamily (posT T) (hposT T))
  let : ∀ T, IsProbabilityMeasure (QT T) := fun T => fullTape_probability hk0 (mul_pos (hposT T) hI)
  have hfixed (T : ℝ) (hT : 0 < T) :
      Tendsto (fun a => Rfix a ⌊T/ρ a⌋₊) (𝓝[>] (0:ℝ)) (𝓝 (riskLim T)) := by
    have he : posT T = T := ite_eq_left hT
    change Tendsto _ _ (𝓝 (∫ w, min 1 (Real.exp (g T w)) ∂Q (posT T)))
    convert (hg T).2.2.2 using 1
    simp only [he]
  let C := I*(∫ x, RareHeavyHellinger.H b x ∂RarePoissonIntensity.intensity κ 1)/2
  have hC : 0 < C := half_pos (mul_pos hI (RareHeavyHellinger.h_pos hk1 hk2 (by norm_num) hb))
  have hAff (T : ℝ) (hT : 0 < T) :
      (∫ w, Real.sqrt (f T w) ∂QT T) = Real.exp (-C*T) := by
    have e := RareHeavyHellinger.shell_affinity hk1 hk2 (mul_pos (hposT T) hI) hb.le
      (g T) (hg T).1 (hg T).2.2.1
    change (∫ w, Real.sqrt (Real.exp (g T w)) ∂fullTape κ (posT T*I)) = _
    rw [e,RareHeavyHellinger.intensity_H_scale (mul_nonneg (hposT T).le hI.le)]
    congr 1
    have he : posT T = T := ite_eq_left hT
    rw [he]
    dsimp [C]
    ring
  have ends := RareHeavyHellinger.overlap_exposure_limits QT f
    (fun T _ => (hg T).1) (fun _ _ _ => Real.exp_nonneg _) (fun T _ => (hg T).2.1) hC hAff
  have hrisk := original_extreme_to_fixed μ ν hq.le hq1 hb hbc ρ hp n riskLim hfixed
  exact ⟨fun hn => hrisk.1 hn ends.1, fun hn => hrisk.2 hn ends.2⟩

end RarePhysicalFamilyApprox
