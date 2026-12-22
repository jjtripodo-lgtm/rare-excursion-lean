module

public import RareEntropyRegular
public import ExcursionLogRemainderFTC
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
namespace RareEntropyRegular

noncomputable def ψ (z : ℝ) : ℝ := if 0 < z then (z-Real.log (1+z))/z^2 else 1/2

theorem ψ_measurable : Measurable ψ :=
  (((measurable_id.sub ((measurable_const.add measurable_id).log)).div (measurable_id.pow_const _)).ite
    measurableSet_Ioi measurable_const)

theorem ψ_exact {z : ℝ} (hz : 0 ≤ z) :
    Real.log (1+z) = z-z^2*ψ z := by
  rcases hz.eq_or_lt with h | h
  · simp [← h, ψ]
  · rw [ψ, ite_eq_left h, mul_div_cancel₀ _ (pow_ne_zero _ h.ne')]
    ring

theorem ψ_integral {z : ℝ} (hz : 0 ≤ z) : ψ z = ∫ u in (0:ℝ)..1, u/(1+z*u) := by
  rcases hz.eq_or_lt with h | h
  · simp [← h,ψ,integral_id]
  · have he := ExcursionLogRemainderFTC.signed_remainder_eq_intervalIntegral 1 h.le
    have he' : z-Real.log (1+z) = ∫ u in 0..z, u/(1+u) := by
      unfold ExcursionLogRemainderFTC.remainder at he
      simp [ExcursionLogRemainderFTC.polynomial] at he
      linarith
    have hm := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := (1:ℝ))
      (fun u => u/(1+u)) z
    simp only [mul_zero,mul_one,smul_eq_mul] at hm
    rw [ψ, ite_eq_left h, he', ← hm]
    have hh (u : ℝ) : z*u/(1+z*u) = z*(u/(1+z*u)) := mul_div_assoc _ _ _
    simp_rw [hh, intervalIntegral.integral_const_mul]
    field_simp

theorem ψ_bounds {z : ℝ} (hz : 0 ≤ z) : 1/(2*(1+z)) ≤ ψ z ∧ ψ z ≤ 1/2 := by
  rw [ψ_integral hz]
  have hh : IntervalIntegrable (fun u : ℝ => u/(1+z*u)) volume 0 1 :=
    (continuous_id.continuousOn.div
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn)
      (fun u hu => (show 0 < 1+z*u by nlinarith [mul_nonneg hz hu.1]).ne')).intervalIntegrable_of_Icc zero_le_one
  have hu : IntervalIntegrable (fun u : ℝ => u) volume 0 1 := continuous_id.intervalIntegrable _ _
  have hl : IntervalIntegrable (fun u : ℝ => u/(1+z)) volume 0 1 := hu.div_const _
  have hlow := intervalIntegral.integral_mono_on zero_le_one hl hh (fun u hu =>
    div_le_div_of_nonneg_left hu.1 (by nlinarith [mul_nonneg hz hu.1])
      (by nlinarith [mul_le_mul_of_nonneg_left hu.2 hz]))
  have hupp := intervalIntegral.integral_mono_on zero_le_one hh hu (fun u hu =>
    div_le_self hu.1 (by nlinarith [mul_nonneg hz hu.1]))
  rw [intervalIntegral.integral_div, integral_id] at hlow
  rw [integral_id] at hupp
  norm_num at hlow hupp
  constructor
  · simpa only [div_div] using hlow
  · exact hupp

theorem ψ_tendsto : Tendsto ψ (𝓝[≥] (0:ℝ)) (𝓝 (1/2)) := by
  have h : ContinuousAt (fun z : ℝ => 1/(2*(1+z))) 0 :=
    continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
      (show (2:ℝ)*(1+0) ≠ 0 by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [add_zero,mul_one] using h.tendsto.mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ici 0)] with z hz
    exact (ψ_bounds hz).1
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ici 0)] with z hz
    exact (ψ_bounds hz).2

theorem exact_regular_charge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → ℝ) (hWm : Measurable W)
    (hW : Integrable W μ) (hW2 : Integrable (fun w => W w^2) μ)
    (hWn : ∀ w, 0 ≤ W w) {t r : ℝ} (ht : 0 ≤ t) (hr : r < 1)
    (hstationary : (∫ w, W w ∂μ) = r * ∫ w, (1+W w)/(1+t*W w) ∂μ) :
    (∫ w, Real.log (1+t*W w) ∂μ) =
      (r/(1-r))*t - t^2*((r/(1-r))*(∫ w, W w*(1+W w)/(1+t*W w) ∂μ) +
        ∫ w, W w^2*ψ (t*W w) ∂μ) := by
  let R : Ω → ℝ := fun w => W w*(1+W w)/(1+t*W w)
  let Q : Ω → ℝ := fun w => W w^2*ψ (t*W w)
  have hR : Integrable R μ := by
    have hRm : Measurable R := (hWm.mul (measurable_const.add hWm)).div
      (measurable_const.add (measurable_const.mul hWm))
    have hm := hW.add hW2
    apply hm.mono hRm.aestronglyMeasurable
    apply ae_of_all
    intro w
    change ‖R w‖ ≤ ‖W w+W w^2‖
    have hn := hWn w
    have hRn : 0 ≤ R w := div_nonneg (mul_nonneg hn (by linarith)) (by linarith [mul_nonneg ht hn])
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hRn,abs_of_nonneg (add_nonneg hn (sq_nonneg _))]
    have hRw : R w ≤ W w*(1+W w) := div_le_self (mul_nonneg hn (by linarith)) (by linarith [mul_nonneg ht hn])
    exact hRw.trans_eq (by ring)
  have hQ : Integrable Q μ := by
    have hm : Measurable Q := (hWm.pow_const _).mul (ψ_measurable.comp (measurable_const.mul hWm))
    apply (hW2.div_const (2:ℝ)).mono hm.aestronglyMeasurable
    apply ae_of_all
    intro w
    have hn := hWn w
    have hb := ψ_bounds (mul_nonneg ht hn)
    have hψ : 0 ≤ ψ (t*W w) := le_trans (by positivity) hb.1
    change ‖Q w‖ ≤ ‖W w^2 / 2‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) hψ),
      abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 2))]
    exact (mul_le_mul_of_nonneg_left hb.2 (sq_nonneg (W w))).trans_eq (by ring)
  have hU := reg_first_moment_exact μ W hW hR hWn ht hr hstationary
  have heq (w : Ω) : Real.log (1+t*W w) = t*W w-t^2*Q w := by
    rw [ψ_exact (mul_nonneg ht (hWn w))]
    dsimp [Q]
    ring
  simp_rw [heq]
  have hInt := integral_sub (hW.const_mul t) (hQ.const_mul (t^2))
  rw [hInt,integral_const_mul,integral_const_mul,hU]
  ring

end RareEntropyRegular
