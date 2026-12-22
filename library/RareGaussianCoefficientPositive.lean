module

public import RareRegularPositive
public import RareRegularVariance
public import ExcursionHeadlineConstants

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace RareGaussianCoefficientPositive
open RareRawStationaryBlock ExcursionPerpetuityAtRoot RarePhysicalMultiplier

theorem regular_emission_pos {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hAC : ν ≪ μ) (hne : ν ≠ μ) {q τ : ℝ} (hq : 0 < q) (hq1 : q < 1) (hτ : 0 < τ)
    (hI : Integrable (fun y => (multiplier 0 q μ ν y)^2) μ)
    (hr : (∫ y, (multiplier 0 q μ ν y)^2 ∂μ) < 1) :
    let r := ∫ y, (multiplier 0 q μ ν y)^2 ∂μ
    0 < τ * ((1+q) * (r-q^2)/(q^2*(1-q)*(1-r))) := by
  dsimp only
  have h := RareEntropyRegular.distinct_emission_second_moment_strict μ ν hAC hne hq hI
  exact mul_pos hτ (div_pos (mul_pos (by linarith) (sub_pos.mpr h))
    (mul_pos (mul_pos (sq_pos_of_pos hq) (sub_pos.mpr hq1)) (sub_pos.mpr hr)))

theorem regular_actual_score_pos {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (A : ℕ → Ω → ℝ)
    (mA : ∀ n, Measurable (A n)) (hA : ∀ n x, 0 ≤ A n x)
    (hd : ∀ n, Measure.map (A n) ρ = Measure.map (A 0) ρ) (hi : iIndepFun A ρ)
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hAC : ν ≪ μ) (hne : ν ≠ μ) {q τ : ℝ} (hq : 0 < q) (hq1 : q < 1) (hτ : 0 < τ)
    (hLaw : Measure.map (A 0) ρ = Measure.map (multiplier 0 q μ ν) μ)
    (hI : Integrable (A 0) ρ)
    (hI₂ : Integrable (fun x => (A 0 x)^2) ρ)
    (hqM : (∫ x, A 0 x ∂ρ) = q)
    (hr : (∫ x, (A 0 x)^2 ∂ρ) < 1) :
    let c := (1-q)/q
    0 < τ * ((1+q)/(1-q)) *
      ∫ x, (Z c 0 (fun j => A j x) - 1)^2 ∂ρ := by
  dsimp only
  have mf : Measurable (fun z : ℝ => z^2) := measurable_id.pow_const _
  have mm : Measurable (multiplier 0 q μ ν) := by
    unfold multiplier
    fun_prop
  have hm : Integrable (fun y => (multiplier 0 q μ ν y)^2) μ := by
    apply (integrable_map_measure mf.aestronglyMeasurable mm.aemeasurable).1
    rw [← hLaw]
    exact (integrable_map_measure mf.aestronglyMeasurable (mA 0).aemeasurable).2 hI₂
  have eqm : (∫ x, (A 0 x)^2 ∂ρ) = ∫ y, (multiplier 0 q μ ν y)^2 ∂μ := by
    change (∫ x, (fun z : ℝ => z^2) (A 0 x) ∂ρ) =
      ∫ y, (fun z : ℝ => z^2) (multiplier 0 q μ ν y) ∂μ
    rw [← integral_map (mA 0).aemeasurable mf.aestronglyMeasurable,hLaw,
      integral_map mm.aemeasurable mf.aestronglyMeasurable]
  have hVar := RareRegularActualDeletion.regular_variance_closed ρ A mA hA hd hi
    hq hq1 hr hI hI₂ hqM rfl
  dsimp only at hVar
  rw [hVar,eqm]
  have hpos := RareEntropyRegular.distinct_emission_second_moment_strict μ ν hAC hne hq hm
  apply mul_pos (mul_pos hτ (div_pos (by linarith) (by linarith))) (div_pos (sub_pos.mpr hpos) _)
  exact mul_pos (sq_pos_of_pos hq) (sub_pos.mpr (eqm ▸ hr))

theorem critical_actual_pos {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (mA : ∀ n, Measurable (A n)) (hA : ∀ n x, 0 ≤ A n x)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ) (hi : iIndepFun A μ)
    {q τ : ℝ} (hq : 0 < q) (hq1 : q < 1) (hτ : 0 < τ)
    (hqM : (∫ x, A 0 x ∂μ) = q)
    (hkI : Integrable (fun x => (A 0 x)^(2:ℝ)) μ)
    (hr : (∫ x, (A 0 x)^(2:ℝ) ∂μ) = 1)
    (hl : Integrable (fun x => (A 0 x)^(2:ℝ)*Real.log (A 0 x)) μ) :
    let c := (1-q)/q
    let Δ := ∫ x, ExcursionIncrement.inc 2 (perpetuity A x - 1) ∂μ
    let M := ∫ x, (A 0 x)^(2:ℝ)*Real.log (A 0 x) ∂μ
    0 < 2*(τ*(c^(2:ℝ)*Δ^2/(2*M))) := by
  let c := (1-q)/q
  have hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1:ℝ)) := by
    intro he
    have hh := integral_congr_ae he
    rw [hqM] at hh
    simp at hh
    linarith
  have hΔ := (ExcursionHeadlineConstants.delta_positive μ A mA hA hi hd hnot
    (by norm_num : (0:ℝ)<2) hkI hr).2
  have hM := (ExcursionHeadlineConstants.actual_tilted_mean μ A (mA 0) (hA 0) hnot
    (by norm_num : (0:ℝ)<2) hkI hr).1 hl
  have hc : 0 < c := div_pos (by linarith) hq
  dsimp only
  exact mul_pos (by norm_num) (mul_pos hτ
    (div_pos (mul_pos (Real.rpow_pos_of_pos hc _) (sq_pos_of_pos hΔ)) (mul_pos (by norm_num) hM)))

theorem toNNReal_ne_zero {v : ℝ} (hv : 0 < v) : v.toNNReal ≠ 0 := by
  intro h
  have hh := congrArg (fun x : ℝ≥0 => (x:ℝ)) h
  simp [Real.coe_toNNReal v hv.le, hv.ne'] at hh

end RareGaussianCoefficientPositive
