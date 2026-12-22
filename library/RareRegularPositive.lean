module

public import RarePhysicalMultiplier
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace RareEntropyRegular
open RarePhysicalMultiplier

theorem distinct_emission_second_moment_strict {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hAC : ν ≪ μ) (hne : ν ≠ μ) {q : ℝ} (hq : 0 < q)
    (hAi₂ : Integrable (fun y => (multiplier 0 q μ ν y)^2) μ) :
    q^2 < ∫ y, (multiplier 0 q μ ν y)^2 ∂μ := by
  let A := multiplier 0 q μ ν
  have hA := multiplier_mean_real 0 q μ ν hAC zero_lt_one hq.le
  have hmean : (∫ y, A y ∂μ) = q := by simpa [A] using hA.2
  have hvar : Integrable (fun y => (A y-q)^2) μ := by
    have he : (fun y => (A y-q)^2) = fun y => (A y)^2 - (2*q)*A y + q^2 := by
      funext y
      ring
    rw [he]
    exact (hAi₂.sub (hA.1.const_mul (2*q))).add (integrable_const _)
  have hs : Integrable (fun y => A y ^ 2 - (2*q)*A y) μ := hAi₂.sub (hA.1.const_mul (2*q))
  have hlin : Integrable (fun y => (2*q)*A y) μ := hA.1.const_mul _
  have hid : (∫ y, (A y-q)^2 ∂μ) = (∫ y, (A y)^2 ∂μ) - q^2 := by
    simp_rw [show ∀ y, (A y-q)^2 = (A y)^2 - (2*q)*A y + q^2 by intro y; ring]
    rw [integral_add hs (integrable_const (q^2)),
      integral_sub hAi₂ hlin, integral_const_mul, hmean]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  by_contra! h
  have hzero : (∫ y, (A y-q)^2 ∂μ) = 0 :=
    le_antisymm (hid.trans_le (sub_nonpos.mpr h)) (integral_nonneg (fun y => sq_nonneg _))
  have haz := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all μ (fun y => sq_nonneg (A y-q))) hvar).1 hzero
  have hrn : ν.rnDeriv μ =ᵐ[μ] (fun _ => 1) := by
    filter_upwards [haz, Measure.rnDeriv_ne_top ν μ] with y hy hyf
    have hh : A y = q := by
      have hz : A y-q = 0 := by
        change (A y-q)^2 = 0 at hy
        exact (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp hy
      exact sub_eq_zero.mp hz
    have hh' : q * (ν.rnDeriv μ y).toReal = q := by simpa [A, multiplier] using hh
    have hreal : (ν.rnDeriv μ y).toReal = 1 := by
      apply mul_left_cancel₀ hq.ne'
      simpa using hh'
    rw [← ENNReal.ofReal_toReal hyf, hreal, ENNReal.ofReal_one]
  apply hne
  rw [← Measure.withDensity_rnDeriv_eq ν μ hAC, withDensity_congr_ae hrn]
  exact withDensity_one

theorem regular_coefficient_pos {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hAC : ν ≪ μ) (hne : ν ≠ μ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hAi₂ : Integrable (fun y => (multiplier 0 q μ ν y)^2) μ)
    (hM₂ : (∫ y, (multiplier 0 q μ ν y)^2 ∂μ) < 1) :
    let m₂ := ∫ y, (multiplier 0 q μ ν y)^2 ∂μ
    0 < (1+q)*(m₂-q^2)/(2*q^2*(1-q)*(1-m₂)) := by
  dsimp only
  have hv := distinct_emission_second_moment_strict μ ν hAC hne hq hAi₂
  exact div_pos (mul_pos (by linarith) (sub_pos.mpr hv))
    (mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hq)) (sub_pos.mpr hq1))
      (sub_pos.mpr hM₂))

end RareEntropyRegular
