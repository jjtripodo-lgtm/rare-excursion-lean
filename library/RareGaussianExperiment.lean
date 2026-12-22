module

public import RareLimitingGaussian
public import RareGaussianLogCharacteristic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace RareGaussianExperiment
open RareLimitingGaussian RareGaussianLogCharacteristic

theorem alternative_eq_shift (v : ℝ≥0) (h : ℝ) :
    alternative (gaussianReal 0 v) v h = gaussianReal ((v:ℝ)*h) v := by
  by_cases hv : v = 0
  · subst v
    simp only [NNReal.coe_zero, zero_mul, gaussianReal_zero_var]
    apply Measure.ext
    intro S mS
    rw [alternative, withDensity_apply _ mS, ← lintegral_indicator mS, lintegral_dirac]
    by_cases hs : 0 ∈ S <;> simp [hs,weight]
  · have mW : Measurable (fun z => ENNReal.ofReal (weight v h z)) :=
      ((measurable_const.mul measurable_id).sub measurable_const).exp.ennreal_ofReal
    rw [alternative,gaussianReal_of_var_ne_zero 0 hv,
      gaussianReal_of_var_ne_zero _ hv, ← withDensity_mul _ (measurable_gaussianPDF 0 v)
        mW]
    congr 1
    funext z
    simp only [Pi.mul_apply,gaussianPDF_def,gaussianPDFReal_def,sub_zero,weight]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 3
    have hV : (v:ℝ) ≠ 0 := by exact_mod_cast hv
    field_simp
    ring

noncomputable def logs {ι : Type*} (v : ℝ≥0) (h : ι → ℝ) (z : ℝ) (i : ι) : ℝ :=
  logLikelihood v (h i) z

theorem logs_measurable {ι : Type*} (v : ℝ≥0) (h : ι → ℝ) :
    Measurable (logs v h) :=
  Measurable.of_eval (fun _i => (measurable_const.mul measurable_id).sub measurable_const)

noncomputable def gridNull {ι : Type*} (v : ℝ≥0) (h : ι → ℝ) : Measure (ι → ℝ) :=
  (gaussianReal 0 v).map (logs v h)

noncomputable def gridAlt {ι : Type*} (v : ℝ≥0) (h : ι → ℝ) (i : ι) : Measure (ι → ℝ) :=
  (gaussianReal ((v:ℝ)*h i) v).map (logs v h)

theorem grid_alternative_density {ι : Type*} (v : ℝ≥0) (h : ι → ℝ) (i : ι) :
    gridAlt v h i =
      (gridNull v h).withDensity (fun x => ENNReal.ofReal (Real.exp (x i))) := by
  let d : (ι → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (x i))
  have md : Measurable d := (measurable_pi_apply i).exp.ennreal_ofReal
  let F := logs v h
  have mF : Measurable F := logs_measurable v h
  apply Measure.ext
  intro S mS
  unfold gridAlt gridNull
  rw [← alternative_eq_shift,alternative,Measure.map_apply mF mS,
    withDensity_apply _ (mF mS),withDensity_apply _ mS,
    ← lintegral_indicator (mF mS),← lintegral_indicator mS,
    lintegral_map (md.indicator mS) mF]
  congr 1

 theorem grid_mean_one {ι : Type*} (v : ℝ≥0) (h : ι → ℝ) (i : ι) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (x i)) ∂gridNull v h) = 1 := by
  have hPr : IsProbabilityMeasure (gridAlt v h i) :=
    (Measure.isProbabilityMeasure_map_iff (logs_measurable v h).aemeasurable).mpr inferInstance
  have hm := hPr.measure_univ
  rw [grid_alternative_density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hm
  exact hm

theorem grid_alternative_rnDeriv {ι : Type*} (v : ℝ≥0) (h : ι → ℝ) (i : ι) :
    (gridAlt v h i).rnDeriv (gridNull v h) =ᵐ[gridNull v h]
      fun x => ENNReal.ofReal (Real.exp (x i)) := by
  have hPr : IsProbabilityMeasure (gridNull v h) :=
    (Measure.isProbabilityMeasure_map_iff (logs_measurable v h).aemeasurable).mpr inferInstance
  rw [grid_alternative_density]
  exact Measure.rnDeriv_withDensity _ (measurable_pi_apply i).exp.ennreal_ofReal

theorem grid_null_projections_char {ι : Type*} [Fintype ι] (v : ℝ≥0) (h u : ι → ℝ) :
    charFun ((gridNull v h).map (fun x => ∑ i, u i*x i)) 1 =
      Complex.exp (-((v:ℝ):ℂ) / 2 *
        ((↑(∑ i, u i * (h i)^2 : ℝ) : ℂ) * Complex.I +
          (↑(∑ i, u i * h i : ℝ) : ℂ)^2)) := by
  have hm : Measurable (fun x : ι → ℝ => ∑ i, u i*x i) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
  rw [gridNull,Measure.map_map hm (logs_measurable v h)]
  exact finite_grid_characteristic v h u

end RareGaussianExperiment
