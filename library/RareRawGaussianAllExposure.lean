module

public import RareGaussianOriginalExtremes
public import RareRetainedRootArray

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareSequenceComparison RareStationaryStripBounds RareRawStationaryBlock
open RareGaussianProductGrid ExcursionPerpetuityAtRoot RareRandomizedRiskTransfer RareGaussianRisk

theorem critical_scale_tends_zero :
    Tendsto RareCriticalInnovation.ρ (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hg : ∀ᶠ a in 𝓝[>] (0:ℝ), 0≤RareCriticalInnovation.ρ a ∧
      RareCriticalInnovation.ρ a ≤ (RareBlockBudgets.block a:ℝ)*RareCriticalInnovation.ρ a := by
    filter_upwards [RareStationaryCharacteristicProduct.critical_scale_positive,
      RareHeavyActualDeletion.manuscript_depth_diverges.eventually (eventually_ge_atTop 1)] with a ha hb
    exact ⟨ha.le, le_mul_of_one_le_left ha.le (by exact_mod_cast hb)⟩
  exact squeeze_zero' (hg.mono fun _ h => h.1) (hg.mono fun _ h => h.2) critical_block_exposure_zero

-- Bounded budget for physical coefficient and exposure assembly.
set_option maxHeartbeats 1000000 in
theorem original_regular_gaussian_extreme_exposures {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y,r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (hneq : ν ≠ μ)
    (y₀ : Y) {q H : ℝ} (n : ℝ → ℕ) (hq : 0<q) (hq1 : q<1) (hH : 0≤H) {b c₁ : ℝ} (hb : 0 < b) (hbc : b ≤ c₁) (hcH : c₁ ≤ H)
    (hi₂ : Integrable (fun y => (q*r y)^2) μ) (hm₂ : (∫ y, (q*r y)^2 ∂μ)<1)
    :
    let R := fun a m => value (Measure.pi (fun _ : Fin m => μ))
      (fun t : Icc b c₁ => originalObservationLaw μ ν q a m t)
    ((Tendsto (fun a => (n a:ℝ)*(fun a : ℝ => a^2) a) (𝓝[>] (0:ℝ)) (𝓝 0)) →
      Tendsto (fun a => R a (n a)) (𝓝[>] (0:ℝ)) (𝓝 1)) ∧
    ((Tendsto (fun a => (n a:ℝ)*(fun a : ℝ => a^2) a) (𝓝[>] (0:ℝ)) atTop) →
      Tendsto (fun a => R a (n a)) (𝓝[>] (0:ℝ)) (𝓝 0)) := by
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
    μ ν hac hneq hq hq1 (by norm_num : (0:ℝ)<1) eA (tape_integrable_multiplier μ r ir q 0)
    (by simpa only [Real.rpow_two] using hia) hQ (by simpa only [Real.rpow_two] using hma)
  dsimp only at hvp
  let B := ∫ w, (Z ((1-q)/q) 0 (fun j => A j w)-1)^2 ∂P
  have he : 2*(1*(B*(q/(1-q)+1/2))) = 1*((1+q)/(1-q))*B := by
    field_simp [sub_ne_zero.mpr hq1.ne']
    ring
  let I := 2*(B*(q/(1-q)+1/2))
  have hvn : 0 < I := by simpa only [I,one_mul] using (show
    0 < 2*(1*(B*(q/(1-q)+1/2))) from he.symm ▸ hvp)
  have ha : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), a ∈ Ioi 0 := self_mem_nhdsWithin
  have hρp : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 0<a^2 :=
    ha.mono (fun a h => sq_pos_of_pos (show 0<a from h))
  have hρ0 : Tendsto (fun a : ℝ => a^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hl : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_pow two_ne_zero] using hl.pow 2
  apply gaussian_original_extreme_from_fixed μ ν hq.le hq1 hb hbc (fun a => a^2) hρp hρ0 n hvn
  intro T hT m htm
  have heT : T*I = 2*(T*(B*(q/(1-q)+1/2))) := by unfold I; ring
  rw [heT]
  exact original_regular_gaussian_minimax μ ν r mr ir hr h1 hν hneq y₀ m hq hq1 hH
    hb hbc hcH hi₂ hm₂ hT htm


-- Bounded budget for physical coefficient and exposure assembly.
set_option maxHeartbeats 1000000 in
theorem original_critical_gaussian_extreme_exposures {Y : Type*} [MeasurableSpace Y]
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
    :
    let R := fun a m => value (Measure.pi (fun _ : Fin m => μ))
      (fun t : Icc b c₁ => originalObservationLaw μ ν q a m t)
    ((Tendsto (fun a => (n a:ℝ)*RareCriticalInnovation.ρ a) (𝓝[>] (0:ℝ)) (𝓝 0)) →
      Tendsto (fun a => R a (n a)) (𝓝[>] (0:ℝ)) (𝓝 1)) ∧
    ((Tendsto (fun a => (n a:ℝ)*RareCriticalInnovation.ρ a) (𝓝[>] (0:ℝ)) atTop) →
      Tendsto (fun a => R a (n a)) (𝓝[>] (0:ℝ)) (𝓝 0)) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A := multiplier q r
  obtain ⟨mA,iA,nA,hd,hm,_⟩ := original_tape_input μ r mr hr ir h1 hq hq1
  have hQ : (∫ w, A 0 w ∂P) = q := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (nA 0)),hm,ENNReal.toReal_ofReal hq.le]
    exact (mA 0).aestronglyMeasurable
  have hvp := RareGaussianCoefficientPositive.critical_actual_pos P A mA nA hd iA
    hq hq1 (by norm_num : (0:ℝ)<1) hQ hki hk hμ
  dsimp only at hvp
  let C := (1-q)/q
  let Δ := ∫ w, ExcursionIncrement.inc 2 (perpetuity A w-1) ∂P
  let M := ∫ w, (A 0 w)^(2:ℝ)*Real.log (A 0 w) ∂P
  let I := 2*((C^(2:ℝ)*Δ^2)/(2*M))
  have hvn : 0 < I := by simpa only [I,C,Δ,M,one_mul] using hvp
  apply gaussian_original_extreme_from_fixed μ ν hq.le hq1 hb hbc RareCriticalInnovation.ρ
    RareStationaryCharacteristicProduct.critical_scale_positive critical_scale_tends_zero n hvn
  intro T hT m htm
  have heT : T*I = 2*(T*((C^(2:ℝ)*Δ^2)/(2*M))) := by unfold I; ring
  rw [heT]
  exact original_critical_gaussian_minimax μ ν r mr ir hr h1 hν y₀ m hq hq1 hH
    hb hbc hcH hki hk hna hμ hT htm

end RarePhysicalFamilyApprox
