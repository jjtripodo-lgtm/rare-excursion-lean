module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

public section

/-! Exact positive triangular Tonelli step. Here both measures are already
restricted to the positive half-line. No tail decay or finiteness is assumed.
Source-only pending serial replay. -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionPositiveTonelli

theorem positive_triangle_swap (f g : ℝ → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    (∫⁻ y, g y * (∫⁻ t in Iio y, f t ∂μ) ∂μ) =
    ∫⁻ t, f t * (∫⁻ y in Ioi t, g y ∂μ) ∂μ := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F : ℝ → ℝ → ℝ≥0∞ := fun y t => if t < y then g y * f t else 0
  have hF : Measurable (Function.uncurry F) := by
    have hD : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    exact ((hg.comp measurable_fst).mul (hf.comp measurable_snd)).indicator hD
  have hrow (y : ℝ) :
      (∫⁻ t, F y t ∂μ) = g y * (∫⁻ t in Iio y, f t ∂μ) := by
    have hEq : F y = (Iio y).indicator (fun t => g y * f t) := by
      funext t
      simp only [F, indicator, mem_Iio]
    rw [hEq, lintegral_indicator measurableSet_Iio, lintegral_const_mul _ hf]
  have hcol (t : ℝ) :
      (∫⁻ y, F y t ∂μ) = f t * (∫⁻ y in Ioi t, g y ∂μ) := by
    have hEq : (fun y => F y t) = (Ioi t).indicator (fun y => f t * g y) := by
      funext y
      simp only [F, indicator, mem_Ioi, mul_comm]
    rw [hEq, lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ hg]
  change (∫⁻ y, g y * (∫⁻ t in Iio y, f t ∂μ) ∂μ) =
    ∫⁻ t, f t * (∫⁻ y in Ioi t, g y ∂μ) ∂μ
  simpa only [hrow, hcol] using
    (lintegral_lintegral_swap (μ := μ) (ν := μ) hF.aemeasurable)

end ExcursionPositiveTonelli
