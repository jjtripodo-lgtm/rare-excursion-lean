module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace ExcursionRenewalEquation

theorem sum_conv_right {ι : Type*} (L : ι → Measure ℝ) (F : Measure ℝ) [SFinite F] :
    (Measure.sum L).conv F = Measure.sum (fun n => (L n).conv F) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_conv hf, lintegral_sum_measure, lintegral_sum_measure]
  exact tsum_congr (fun n => (Measure.lintegral_conv hf).symm)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The renewal equation for the actual sum of the laws of all partial
positions, derived using independent fresh increments. -/
theorem renewal_equation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S W : ℕ → Ω → ℝ) (hS : ∀ n, Measurable (S n)) (hW : ∀ n, Measurable (W n))
    (hzero : ∀ ω, S 0 ω = 0) (hstep : ∀ n ω, S (n+1) ω = S n ω + W n ω)
    (hi : ∀ n, S n ⟂ᵢ[μ] W n) (F : Measure ℝ) [SFinite F] (hF : ∀ n, μ.map (W n) = F) :
    let U := Measure.sum (fun n => μ.map (S n))
    U = Measure.dirac 0 + U.conv F := by
  dsimp only
  have hnext (n : ℕ) : μ.map (S (n+1)) = (μ.map (S n)).conv F := by
    rw [Measure.conv, ← hF n, ← (hi n).map_prod_eq_prod_map_map
      (hS n).aemeasurable (hW n).aemeasurable, Measure.map_map measurable_add ((hS n).prodMk (hW n))]
    exact congrArg (fun G : Ω → ℝ => μ.map G) (funext (hstep n))
  have h0 : μ.map (S 0) = Measure.dirac 0 := by
    rw [show S 0 = fun _ => (0 : ℝ) from funext hzero, Measure.map_const, measure_univ, one_smul]
  rw [sum_conv_right]
  ext s hs
  rw [add_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs,
    tsum_eq_zero_add' CompleteLattice.summable, h0]
  exact congrArg (fun a : ℝ≥0∞ => Measure.dirac (0 : ℝ) s + a)
    (tsum_congr (fun n => congrArg (fun N : Measure ℝ => N s) (hnext n)))

end ExcursionRenewalEquation
