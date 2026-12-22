module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

@[expose] public section

open MeasureTheory
namespace ExcursionHarmonicEnergy

/-- The exact one-step energy defect of a bounded harmonic function, on any
probability law of the present position and an independent increment. -/
theorem energy_step (μ F : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure F]
    (h : ℝ → ℝ) (hh : Measurable h) (C : ℝ) (hC : ∀ x, |h x| ≤ C)
    (harm : ∀ x, (∫ y, h (x+y) ∂F) = h x) :
    (∫ z : ℝ × ℝ, (h (z.1+z.2) - h z.1)^2 ∂μ.prod F) =
      (∫ z : ℝ × ℝ, h (z.1+z.2)^2 ∂μ.prod F) - (∫ x, (h x)^2 ∂μ) := by
  have hmeas : Measurable (fun z : ℝ × ℝ => h (z.1+z.2)) := hh.comp (by fun_prop)
  have hfst : Measurable (fun z : ℝ × ℝ => h z.1) := hh.comp measurable_fst
  have hi : Integrable (fun z : ℝ × ℝ => h (z.1+z.2)^2) (μ.prod F) := by
    apply Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable (C^2)
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_pow, sq_abs]
    nlinarith [hC (z.1+z.2), abs_nonneg (h (z.1+z.2)), sq_abs (h (z.1+z.2))]
  have hj : Integrable (fun z : ℝ × ℝ => h z.1^2) (μ.prod F) := by
    apply Integrable.of_bound (hfst.pow_const 2).aestronglyMeasurable (C^2)
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_pow, sq_abs]
    nlinarith [hC z.1, abs_nonneg (h z.1), sq_abs (h z.1)]
  have hk : Integrable (fun z : ℝ × ℝ => (2*h z.1)*h (z.1+z.2)) (μ.prod F) := by
    apply Integrable.of_bound (((measurable_const.mul hfst).mul hmeas).aestronglyMeasurable) (2*C^2)
    filter_upwards with z
    change ‖(2 * h z.1) * h (z.1+z.2)‖ ≤ 2 * C^2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    have hC0 := (abs_nonneg (h z.1)).trans (hC z.1)
    nlinarith [mul_le_mul (hC z.1) (hC (z.1+z.2)) (abs_nonneg _) hC0]
  have hI :
      (∫ z : ℝ × ℝ, (2*h z.1)*h (z.1+z.2) ∂μ.prod F) = ∫ x, 2*(h x)^2 ∂μ := by
    rw [integral_prod _ hk]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      change (∫ y, (2*h x)*h (x+y) ∂F) = 2*(h x)^2
      rw [integral_const_mul, harm x]
      ring)
  have hJ : (∫ z : ℝ × ℝ, h z.1^2 ∂μ.prod F) = ∫ x, (h x)^2 ∂μ := by
    rw [integral_prod _ hj]
    simp
  calc
    _ = ∫ z : ℝ × ℝ, (h (z.1+z.2)^2 - (2*h z.1)*h (z.1+z.2)) + h z.1^2 ∂μ.prod F := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by ring)
    _ = _ := by
      rw [integral_add (show Integrable (fun z : ℝ × ℝ =>
        h (z.1+z.2)^2 - (2*h z.1)*h (z.1+z.2)) (μ.prod F) from hi.sub hk) hj,
        integral_sub hi hk, hI, hJ, integral_const_mul]
      ring

/-- If a fixed nonnegative defect is dominated by every one-step energy
increase of a bounded-energy sequence, it is zero. -/
theorem defect_eq_zero (D C : ℝ) (E : ℕ → ℝ) (hD : 0 ≤ D)
    (hbd : ∀ n, E n ≤ C) (hd : ∀ n, D ≤ E (n+1)-E n) : D = 0 := by
  by_contra hne
  have hpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hne)
  obtain ⟨n, hn⟩ := exists_nat_gt ((C-E 0)/D)
  have hmul := (div_lt_iff₀ hpos).mp hn
  have hg (j : ℕ) : E 0 + (j:ℝ)*D ≤ E j := by
    induction j with
    | zero => simp
    | succ j ih => push_cast; linarith [hd j]
  linarith [hbd n, hg n]

end ExcursionHarmonicEnergy
