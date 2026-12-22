module

public import ExcursionBetaHalfline
public import Mathlib.MeasureTheory.Function.JacobianOneDim
meta import Mathlib.Tactic.Push
meta import Mathlib.Tactic.Ring

@[expose] public section
open Set MeasureTheory
namespace ExcursionBetaIntegrable

theorem integrable_halfline_beta {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    IntegrableOn (fun w : ℝ => w^(x-1)/(1+w)) (Ioi 0) := by
  have hc₁ : 0 < (x:ℂ).re := by simpa using hx
  have hc₂ : 0 < (1-(x:ℂ)).re := by simpa using sub_pos.mpr hx'
  have hC := Complex.betaIntegral_convergent hc₁ hc₂
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hC
  have hRe := Complex.reCLM.integrable_comp hC
  rw [← ExcursionBetaChart.chart_image]
  apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t ht => (ExcursionBetaChart.chart_deriv ht).hasDerivWithinAt)
    ExcursionBetaChart.chart_inj _).mpr
  apply hRe.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  change (((t:ℂ)^((x:ℂ)-1) * (1-(t:ℂ))^((1-(x:ℂ))-1))).re =
    |((1/(1-t)^2) : ℝ)| •
      ((ExcursionBetaChart.toHalfline t)^(x-1)/(1+ExcursionBetaChart.toHalfline t))
  have hcast : ((t^(x-1)*(1-t)^(-x) : ℝ):ℂ) =
      (t:ℂ)^((x:ℂ)-1) * (1-(t:ℂ))^((1-(x:ℂ))-1) := by
    rw [Complex.ofReal_mul,Complex.ofReal_cpow ht.1.le,
      Complex.ofReal_cpow (sub_pos.mpr ht.2).le]
    push_cast
    congr 2; ring
  rw [← hcast,Complex.ofReal_re,
    abs_of_nonneg (div_nonneg zero_le_one (sq_nonneg (1-t))),smul_eq_mul,
    ExcursionBetaHalfline.chart_kernel x ht]

end ExcursionBetaIntegrable
