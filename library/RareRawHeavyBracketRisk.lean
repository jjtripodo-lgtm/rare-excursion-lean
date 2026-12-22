module

public import RareCanonicalBracketLimit
public import RareRawHeavyCompensated
public import RareCanonicalCompactScaled

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareSequenceComparison RareStationaryStripBounds RareCutoffCompound
open RareCompactExperiment RareFiniteCharacteristicGrid RareBlockCharacteristic
open ExcursionPerpetuityAtRoot RareRandomizedRiskTransfer RareBlockBudgets

-- Budget for two dependent experiment comparisons and the finite-affine minimax bridge.
set_option maxHeartbeats 1000000 in
theorem original_heavy_shell_bracket_risk_limit {Y : Type*} [MeasurableSpace Y]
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
    ∃ g : ℝ → (ℕ → CountMarks ℝ) → ℝ,
      (∀ h ∈ Icc 0 H, Measurable (g h)) ∧
      (∀ h ∈ Icc 0 H, Integrable (fun w => Real.exp (g h w)) (fullTape κ R)) ∧
      (∀ h ∈ Icc 0 H, (∫ w, Real.exp (g h w) ∂fullTape κ R)=1) ∧
      (∀ h ∈ Icc 0 H, Tendsto
        (fun k => ∫ w, |Real.exp (shellCutoff κ R h k w)-Real.exp (g h w)| ∂fullTape κ R)
        atTop (𝓝 0)) ∧
      Tendsto (fun a => value (originalObservationLaw μ ν q a (n a) 0)
        (fun t : Icc b c => originalObservationLaw μ ν q a (n a) t)) (𝓝[>] (0:ℝ))
        (𝓝 (∫ w, min 1 (Real.exp (g b w)) ∂fullTape κ R)) := by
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
  let Q := fullTape κ R
  let : IsProbabilityMeasure Q := fullTape_probability hk0 hR
  obtain ⟨g,mg,ig,g1,lg,cg,cr⟩ := original_heavy_compensated_shell_experiment μ ν r mr ir hr h1 hν
    y₀ n hq hq1 hH hk1 hk2 hτ hkI hroot hna hm hT
  let V (h : ℝ) := RareGridComparison.reweight Q (fun w => Real.exp (g h w))
  have hV (h) (hh : h ∈ Icc 0 H) : IsProbabilityMeasure (V h) := by
    constructor
    unfold V RareGridComparison.reweight
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (ig h hh) (ae_of_all _ fun _ => Real.exp_nonneg _),
      g1 h hh,ENNReal.ofReal_one]
  have hcg (k : ℕ) (h : Fin k → ℝ) (hh : ∀ j, h j ∈ Icc 0 H) (t : Grid k) :
      Tendsto (fun a : ℝ =>
        (∫ w, osc t.ofLp h (canonicalScore r q a w) ∂P)^(n a/block a)) (𝓝[>] (0:ℝ))
        (𝓝 (charFun (Q.map (logGrid (fun j => g (h j)))) t)) := by
    rw [cg k h hh t]
    simpa only [R,P,A,canonicalScore,multiplier,smul_smul] using
      RareStationaryCharacteristicProduct.interior_stationary_heavy_product P A mA nA hd iA hne
        hk1 hk2 hq hq1 hma IA hkI hroot hna hm t.ofLp h hH.le hh n hT
  have hcan := canonical_compact_scaled μ r mr hr ir h1 y₀ n hq hq1 hH Q g mg ig g1 hcg
  have h₁ := canonical_bracket_limit_of_char μ r mr hr ir h1 y₀ n hq hq1 hH hb.le hbc hc
    Q (g b) (mg b ⟨hb.le,hbc.trans hc⟩)
    (fun t => hcg 1 (fun _ => b) (fun _ => ⟨hb.le,hbc.trans hc⟩) t)
  let F := 𝓝[>] (0:ℝ)
  have hsmall : Tendsto (fun a : ℝ => (block a:ℝ)*(H*a)) F (𝓝 0) := by
    simpa only [mul_zero] using ((terminal.const_mul H).congr
      (fun a => show H*(a*(block a:ℝ))=(block a:ℝ)*(H*a) by ring))
  have hpos : ∀ᶠ a in F, a ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  have hPC : ∀ᶠ a in F, ∀ h ∈ Icc 0 H, IsProbabilityMeasure (canonicalBlocks μ r q a n h) := by
    filter_upwards [hpos,hsmall.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
      log_tends.eventually (eventually_ge_atTop 1)] with a ha hs hl
    have hD : 0 < strip (2/(-Real.log q)) a := Nat.ceil_pos.mpr
      (mul_pos (div_pos (by norm_num) (by linarith [Real.log_neg hq hq1])) (zero_lt_one.trans_le hl))
    exact (canonical_factor_prob_value μ r mr hr ir h1 y₀ n hq hq1 ha.le hH hb.le hbc hc hD hs.le).1
  have hi : Icc b c ⊆ Icc 0 H := fun _ ht => ⟨hb.le.trans ht.1,ht.2.trans hc⟩
  have hb0 : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl,hH.le⟩
  have hbC : (Icc b c).Nonempty := ⟨b,le_rfl,hbc⟩
  have h₂ := compare_risk_limit (fun a => canonicalBlocks μ r q a n) V (Icc 0 H) (Icc b c)
    hi hbC 0 hb0 hPC hV hcan
  have he := tendsto_nhds_unique h₂ h₁
  have hrawSmall : Tendsto (fun a : ℝ => H*a) F (𝓝 0) := by
    simpa only [mul_zero,id_eq,F] using (tendsto_id.mono_left
      (nhdsWithin_le_nhds : F ≤ 𝓝 (0:ℝ))).const_mul H
  have hPR : ∀ᶠ a in F, ∀ h ∈ Icc 0 H, IsProbabilityMeasure
      (originalObservationLaw μ ν q a (n a) h) := by
    filter_upwards [hpos,hrawSmall.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with a ha hs
    intro h hh
    exact originalObservationLaw_probability _ _ _ hq.le hq1 (mul_nonneg hh.1 ha.le)
      ((mul_le_mul_of_nonneg_right hh.2 ha.le).trans hs.le)
  refine ⟨g,mg,ig,g1,lg,?_⟩
  rw [← he]
  exact compare_risk_limit (fun a => originalObservationLaw μ ν q a (n a)) V (Icc 0 H) (Icc b c)
    hi hbC 0 hb0 hPR hV cr

end RarePhysicalFamilyApprox
