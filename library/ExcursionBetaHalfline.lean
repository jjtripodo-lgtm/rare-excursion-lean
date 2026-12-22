module

public import ExcursionBetaChart
public import ExcursionBetaReflection
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.Push

@[expose] public section
open Set MeasureTheory
namespace ExcursionBetaHalfline

theorem chart_kernel (x : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (1/(1-t)^2) * ((ExcursionBetaChart.toHalfline t)^(x-1)/(1+ExcursionBetaChart.toHalfline t)) =
      t^(x-1)*(1-t)^(-x) := by
  have hv : 0 < 1-t := sub_pos.mpr ht.2
  have hd : 1 + ExcursionBetaChart.toHalfline t = 1/(1-t) := by
    unfold ExcursionBetaChart.toHalfline
    field_simp [hv.ne']; ring
  rw [hd, ExcursionBetaChart.toHalfline, Real.div_rpow ht.1.le hv.le, Real.rpow_neg hv.le]
  have hpow : (1-t)^x = (1-t)^(x-1)*(1-t) := by
    calc
      (1-t)^x = (1-t)^((x-1)+1) := by congr 1; ring
      _ = (1-t)^(x-1)*(1-t) := by rw [Real.rpow_add hv, Real.rpow_one]
  rw [hpow]
  have hp := (Real.rpow_pos_of_pos hv (x-1)).ne'
  field_simp [hv.ne',hp]

theorem ofReal_halfline_integral {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    ((∫ w in Ioi (0 : ℝ), w^(x-1)/(1+w) : ℝ) : ℂ) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ)*(x : ℂ)) := by
  have hc := ExcursionBetaChart.halfline_substitution
    (fun w : ℝ => w^(x-1)/(1+w))
  simp only [smul_eq_mul] at hc
  rw [hc, ← integral_complex_ofReal]
  calc
    (∫ t in Ioo (0:ℝ) 1,
      (((1/(1-t)^2) * ((ExcursionBetaChart.toHalfline t)^(x-1)/
        (1+ExcursionBetaChart.toHalfline t)) : ℝ) : ℂ)) = Complex.betaIntegral (x:ℂ) (1-(x:ℂ)) := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      simp only
      rw [chart_kernel x ht, Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
        Complex.ofReal_cpow (sub_pos.mpr ht.2).le]
      push_cast
      congr 2; ring
    _ = _ := ExcursionBetaReflection.beta_reflection hx hx'

end ExcursionBetaHalfline
