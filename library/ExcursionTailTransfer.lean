module

public import ExcursionLogScalingTonelli
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace ExcursionTailTransfer

theorem shifted_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    {p δ u : ℝ} (hp : 0 < p) (hδ : 0 < δ) :
    μ {ω | u+δ < X ω} ≤ μ {ω | u < Y ω} +
      (∫⁻ ω, ENNReal.ofReal (|X ω-Y ω|^p) ∂μ) /
        ENNReal.ofReal (δ^p) := by
  have hincl : {ω | u+δ < X ω} ⊆ {ω | u < Y ω} ∪
      {ω | ENNReal.ofReal (δ^p) ≤ ENNReal.ofReal (|X ω-Y ω|^p)} := by
    intro w hw
    change u+δ < X w at hw
    by_cases hy : u < Y w
    · exact Or.inl hy
    · apply Or.inr
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow hδ.le _ hp.le
      exact le_trans (by linarith) (le_abs_self _)
  have hM : Measurable (fun w => ENNReal.ofReal (|X w-Y w|^p)) := by fun_prop
  exact (measure_mono hincl).trans ((measure_union_le _ _).trans
    (add_le_add_right (meas_ge_le_lintegral_div hM.aemeasurable (ε := ENNReal.ofReal (δ^p))
      ((ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ _)).ne') ENNReal.ofReal_ne_top) _))

theorem clipped_eq_low_plus_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (hX : Measurable X) (p : ℝ) :
    (∫⁻ w, ENNReal.ofReal ((min (X w) 1)^p) ∂μ) =
      (∫⁻ w in {w | X w ≤ 1}, ENNReal.ofReal (X w ^ p) ∂μ) +
        μ {w | 1 < X w} := by
  have hL : MeasurableSet {w | X w ≤ 1} := measurableSet_le hX measurable_const
  have hR : MeasurableSet {w | 1 < X w} := measurableSet_lt measurable_const hX
  calc
    _ = ∫⁻ w, ({w | X w ≤ 1} : Set Ω).indicator
        (fun w => ENNReal.ofReal (X w ^ p)) w +
        ({w | 1 < X w} : Set Ω).indicator (fun _ => (1 : ℝ≥0∞)) w ∂μ := by
      apply lintegral_congr
      intro w
      by_cases hw : X w ≤ 1
      · simp [hw, not_lt.mpr hw]
      · have hh := lt_of_not_ge hw
        simp [hw, hh, min_eq_right hh.le]
    _ = _ := by
      rw [lintegral_add_left (by apply Measurable.indicator _ hL; fun_prop),
        lintegral_indicator hL, lintegral_indicator_const hR, one_mul]

theorem nonlinear_scaled_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    {p κ t η u : ℝ} (hp : 0 < p) (hu : 0 < u) (hη : 0 < η)
    (K : ℝ≥0∞)
    (h : (∫⁻ ω, ENNReal.ofReal (|t*X ω-Y ω|^p) ∂μ) ≤
      K * ENNReal.ofReal (t^κ)) :
    μ {ω | (1+η)*u < t*X ω} ≤ μ {ω | u < Y ω} +
      K * ENNReal.ofReal (t^κ) / ENNReal.ofReal ((η*u)^p) := by
  have h₀ := shifted_tail μ (fun ω => t*X ω) Y (measurable_const.mul hX) hY
    (u := u) hp (mul_pos hη hu)
  rw [show u+η*u=(1+η)*u by ring] at h₀
  exact h₀.trans (add_le_add_right (ENNReal.div_le_div_right h _) _)
end ExcursionTailTransfer
