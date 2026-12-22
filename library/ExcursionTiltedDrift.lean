module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import ExcursionStrictMoment

@[expose] public section

open MeasureTheory
namespace ExcursionTiltedDrift

theorem tilted_negative_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → ℝ) (hA : Measurable A) (hn : ∀ᵐ x ∂μ, 0 ≤ A x) {κ θ : ℝ}
    (hθ : 0 < θ) (hθκ : θ < κ) :
    ∫ x, Real.exp (-θ * Real.log (A x))
      ∂(μ.withDensity (fun x => ENNReal.ofReal (A x ^ κ))) =
    ∫ x, A x ^ (κ - θ) ∂μ := by
  have hm : Measurable (fun x => ENNReal.ofReal (A x ^ κ)) :=
    (hA.pow_const κ).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hx _)]
  rcases hx.eq_or_lt with hz | hp
  · simp [← hz, Real.zero_rpow (ne_of_gt (lt_trans hθ hθκ)),
      Real.zero_rpow (ne_of_gt (sub_pos.mpr hθκ))]
  · rw [mul_comm (-θ), ← Real.rpow_def_of_pos hp, ← Real.rpow_add hp]
    congr 1

theorem tilted_strict_subroot {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Ω → ℝ) (hA : Measurable A)
    (hAn : ∀ x, 0 ≤ A x) (hnot : ¬ (A =ᵐ[μ] fun _ => (1 : ℝ)))
    {κ θ : ℝ} (hθ : 0 < θ) (hθκ : θ < κ)
    (hkI : Integrable (fun x => (A x)^κ) μ) (hroot : (∫ x, (A x)^κ ∂μ) = 1) :
    (∫ x, Real.exp (-θ * Real.log (A x))
      ∂(μ.withDensity (fun x => ENNReal.ofReal (A x ^ κ)))) < 1 := by
  rw [tilted_negative_moment μ A hA (Filter.Eventually.of_forall hAn) hθ hθκ]
  exact (ExcursionStrictMoment.subroot A hA hAn hnot (sub_pos.mpr hθκ)
    (sub_lt_self _ hθ) hkI hroot).2

end ExcursionTiltedDrift
