module

public import RareGaussianRisk
public import Mathlib.Probability.CDF

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace RareGaussianRisk

theorem standard_tail_cdf (x : ℝ) :
    normalTail x = cdf (gaussianReal 0 1) (-x) := by
  rw [cdf_eq_real]
  have e : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg,neg_zero]
  have s : (fun z : ℝ => -z) ⁻¹' Iic (-x) = Ici x := by
    ext z
    simp
  conv_rhs => rw [← e]
  rw [normalTail,Measure.real,Measure.real,Measure.map_apply measurable_neg measurableSet_Iic,s]

theorem standard_cdf_continuous : Continuous (cdf (gaussianReal 0 1)) := by
  let μ := gaussianReal 0 1
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  apply continuous_iff_continuousAt.2
  intro x
  apply continuousAt_iff_continuous_left'_right'.2
  constructor
  · apply (monotone_cdf μ).continuousWithinAt_Iio_iff_leftLim_eq.2
    have hs : (cdf μ).measure {x} = 0 := by rw [measure_cdf]; exact measure_singleton x
    rw [StieltjesFunction.measure_singleton,ENNReal.ofReal_eq_zero] at hs
    exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl) (by linarith)
  · exact ((cdf μ).right_continuous x).mono Ioi_subset_Ici_self

theorem standard_two_tail_zero : 2 * normalTail 0 = 1 := by
  have e := reflected_tail (v := 1) 0 one_ne_zero
  simp only [mul_zero] at e
  have hc := measureReal_add_measureReal_compl (μ := gaussianReal 0 1)
    (s := Ici (0:ℝ)) measurableSet_Ici
  rw [compl_Ici,← e] at hc
  simpa [normalTail,two_mul] using hc

theorem gaussian_error_small_exposure (a : ℝ) :
    Tendsto (fun τ : ℝ => 2 * normalTail (a * Real.sqrt τ)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have C : Continuous (fun τ : ℝ => 2 * normalTail (a * Real.sqrt τ)) := by
    simp_rw [standard_tail_cdf]
    exact continuous_const.mul (standard_cdf_continuous.comp
      ((continuous_const.mul Real.continuous_sqrt).neg))
  have H := C.continuousAt (x := 0) |>.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simpa only [Real.sqrt_zero,mul_zero,standard_two_tail_zero] using H

theorem gaussian_error_large_exposure {a : ℝ} (ha : 0 < a) :
    Tendsto (fun τ : ℝ => 2 * normalTail (a * Real.sqrt τ)) atTop (𝓝 0) := by
  simp_rw [standard_tail_cdf]
  have H := (tendsto_const_mul_atTop_of_pos ha).2 Real.tendsto_sqrt_atTop
  simpa only [mul_zero,Function.comp_apply] using
    ((tendsto_cdf_atBot (gaussianReal 0 1)).comp (tendsto_neg_atTop_atBot.comp H)).const_mul 2

end RareGaussianRisk
