module

public import ExcursionTiltedLogJoin
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace ExcursionDriftSign

theorem negative_integrable (F : Measure ℝ) {θ : ℝ} (hθ : 0 < θ)
    (he : Integrable (fun x : ℝ => Real.exp (-θ*x)) F) :
    Integrable (fun x : ℝ => max (-x) 0) F := by
  apply (he.const_mul (1/θ)).mono'
    ((measurable_neg.max measurable_const).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  apply max_le
  · have h := Real.add_one_le_exp (-θ*x)
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ hθ).mpr (by nlinarith)
  · positivity

end ExcursionDriftSign

namespace ExcursionDriftSign

theorem mean_positive (F : Measure ℝ) [IsProbabilityMeasure F] {θ : ℝ}
    (hθ : 0 < θ) (hx : Integrable id F)
    (he : Integrable (fun x : ℝ => Real.exp (-θ*x)) F)
    (hm : (∫ x, Real.exp (-θ*x) ∂F) < 1) :
    0 < (∫ x, x ∂F) := by
  have hh : (∫ x, (1-θ*x) ∂F) ≤ ∫ x, Real.exp (-θ*x) ∂F := by
    refine integral_mono ((integrable_const 1).sub (hx.const_mul θ)) he ?_
    intro x
    have h := Real.add_one_le_exp (-θ*x)
    change 1-θ*x ≤ _
    convert h using 1; ring
  rw [integral_sub (f := fun _ => (1 : ℝ)) (g := fun x : ℝ => θ*x)
    (integrable_const 1) (hx.const_mul θ), integral_const,
    smul_eq_mul, mul_one, integral_const_mul] at hh
  have h1 : F.real Set.univ = 1 := by simp [measureReal_def]
  rw [h1] at hh
  have hProd : 0 < θ * (∫ x, x ∂F) := by linarith
  exact pos_of_mul_pos_right hProd hθ.le

end ExcursionDriftSign


namespace ExcursionDriftSign

theorem positive_infinite_of_nonintegrable (F : Measure ℝ) {θ : ℝ} (hθ : 0 < θ)
    (he : Integrable (fun x : ℝ => Real.exp (-θ*x)) F)
    (hI : ¬ Integrable (fun x : ℝ => x) F) :
    (∫⁻ x, ENNReal.ofReal x ∂F) = ⊤ := by
  by_contra hf
  have hn := negative_integrable F hθ he
  have hp : Integrable (fun x : ℝ => max x 0) F := by
    refine ⟨(measurable_id.max measurable_const).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := fun x : ℝ => max x 0) (.of_forall fun _ => le_max_right _ _)]
    convert lt_top_iff_ne_top.mpr hf using 2
    ext x
    by_cases h : 0 ≤ x
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h), ENNReal.ofReal_zero,
        ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h)]
  apply hI
  apply (hp.sub hn).congr
  filter_upwards with x
  change max x 0 - max (-x) 0 = x
  by_cases h : 0 ≤ x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h)),
      zero_sub, neg_neg]

end ExcursionDriftSign
