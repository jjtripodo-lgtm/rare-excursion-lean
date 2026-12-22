module

public import RareCanonicalAffineExperiment
public import ExcursionStrictMoment

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace RareStationaryStripBounds

theorem observable_lp_of_multiplier_moment {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (r : Y → ℝ) (mr : Measurable r) (hr : ∀ y, 0≤r y)
    {q s : ℝ} (hq : 0<q) (hs : 0<s)
    (hi : Integrable (fun y => (q*r y)^s) μ) (hm : (∫ y, (q*r y)^s ∂μ)<1) :
    ∃ R : ℝ, 0≤R ∧ q*R<1 ∧ eLpNorm r (ENNReal.ofReal s) μ ≤ ENNReal.ofReal R := by
  let b := ENNReal.ofReal s
  let A (y : Y) := q*r y
  have ha (y : Y) : 0≤A y := mul_nonneg hq.le (hr y)
  have bb0 : b≠0 := ne_of_gt (ENNReal.ofReal_pos.mpr hs)
  have bbT : b≠∞ := ENNReal.ofReal_ne_top
  have eb : b.toReal=s := ENNReal.toReal_ofReal hs.le
  have hA : eLpNorm A b μ < 1 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal bb0 bbT (mr.const_mul q).aestronglyMeasurable,eb]
    have e (y : Y) : ‖A y‖ₑ^s = ENNReal.ofReal ((A y)^s) := by
      rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (ha y),ENNReal.ofReal_rpow_of_nonneg (ha y) hs.le]
    change (∫⁻ y, ‖A y‖ₑ^s ∂μ)^(1/s) < 1
    rw [lintegral_congr e]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => Real.rpow_nonneg (ha y) _)]
    have hh : ENNReal.ofReal (∫ y, (A y)^s ∂μ) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hm
    simpa using (ENNReal.rpow_lt_rpow_iff (one_div_pos.mpr hs)).2 hh
  have he : eLpNorm A b μ = ENNReal.ofReal q * eLpNorm r b μ := by
    rw [show A = q • r from rfl,eLpNorm_const_smul,Real.eNorm_eq_ofReal_abs,abs_of_pos hq]
  have hrT : eLpNorm r b μ ≠ ∞ := by
    intro h
    rw [he,h,ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hq))] at hA
    exact not_lt_of_ge le_top hA
  let R := (eLpNorm r b μ).toReal
  have hR : ENNReal.ofReal R = eLpNorm r b μ := ENNReal.ofReal_toReal hrT
  refine ⟨R,ENNReal.toReal_nonneg,?_,hR.ge⟩
  rw [he,← hR,← ENNReal.ofReal_mul hq.le,← ENNReal.ofReal_one] at hA
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 hA

theorem observable_subroot_lp {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (mr : Measurable r) (hr : ∀ y, 0≤r y)
    {q k s : ℝ} (hq : 0<q) (hs : 0<s) (hsk : s<k)
    (hne : ¬ (fun y => q*r y) =ᵐ[μ] fun _ => (1:ℝ))
    (hi : Integrable (fun y => (q*r y)^k) μ) (hm : (∫ y, (q*r y)^k ∂μ)=1) :
    ∃ R : ℝ, 0≤R ∧ q*R<1 ∧ eLpNorm r (ENNReal.ofReal s) μ ≤ ENNReal.ofReal R := by
  obtain ⟨hI,hM⟩ := ExcursionStrictMoment.subroot (fun y => q*r y) (mr.const_mul q)
    (fun y => mul_nonneg hq.le (hr y)) hne hs hsk hi hm
  exact observable_lp_of_multiplier_moment μ r mr hr hq hs hI hM
end RareStationaryStripBounds
