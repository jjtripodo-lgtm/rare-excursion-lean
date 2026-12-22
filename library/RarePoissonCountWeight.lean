module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential

@[expose] public section

namespace RarePoissonCountWeight

/-- Finite-intensity compound-Poisson moment calculation, before the cutoff limit.
For iid marks with mean likelihood weight m, the conditional moment at count n
is m^n; the deterministic compensator normalizes this exact count series. -/
theorem normalized_count_moment (r m : ℝ) :
    HasSum (fun n : ℕ =>
      Real.exp (-(r*(m-1))) * (Real.exp (-r)*r^n/(n.factorial:ℝ)) * m^n) 1 := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp (r*m)).mul_left
    (Real.exp (-(r*(m-1)))*Real.exp (-r))
  convert hs using 1
  · funext n
    rw [mul_pow]
    ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, ← Real.exp_add]
    rw [show -(r*(m-1)) + -r + r*m = 0 by ring, Real.exp_zero]


open MeasureTheory in
/-- Exact normalization of the mixed count/mark integral for finite intensity. -/
theorem normalized_finite_mark_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℝ) (L : Ω → ℝ) :
    HasSum (fun n : ℕ =>
      Real.exp (-(r*((∫ x, L x ∂μ)-1))) * (Real.exp (-r)*r^n/(n.factorial:ℝ)) *
        (∫ w : Fin n → Ω, ∏ i, L (w i) ∂Measure.pi (fun _ => μ))) 1 := by
  convert normalized_count_moment r (∫ x, L x ∂μ) using 1
  funext n
  rw [integral_fintype_prod_eq_pow, Fintype.card_fin]

end RarePoissonCountWeight
