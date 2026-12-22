module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring

@[expose] public section
open Set MeasureTheory
open scoped ENNReal

namespace ExcursionPositivePowerTail

theorem power_tail_integral {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) :
    (∫ y in Ioi t, y^(-1-κ)) = t^(-κ)/κ := by
  have he : -1-κ < (-1:ℝ) := by linarith
  rw [integral_Ioi_rpow_of_lt he ht, show (-1:ℝ)-κ+1 = -κ by ring]
  ring

theorem power_tail_lintegral {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) :
    (∫⁻ y in Ioi t, ENNReal.ofReal (y^(-1-κ)) ∂((volume : Measure ℝ).restrict (Ioi 0))) =
      ENNReal.ofReal (t^(-κ)/κ) := by
  rw [Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ht.le)]
  have he : -1-κ < (-1:ℝ) := by linarith
  have hint := integrableOn_Ioi_rpow_of_lt he ht
  have hn : 0 ≤ᵐ[volume.restrict (Ioi t)] (fun y : ℝ => y^(-1-κ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact Real.rpow_nonneg (ht.le.trans hy.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hn, power_tail_integral hκ ht]

end ExcursionPositivePowerTail
