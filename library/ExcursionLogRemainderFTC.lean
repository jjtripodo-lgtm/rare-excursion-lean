module

public import ExcursionCoefficientAlgebra
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public section

/-! Finite-interval FTC for the exact signed log Taylor remainder. -/

open MeasureTheory Set

namespace ExcursionLogRemainderFTC

@[expose] noncomputable def polynomial (y : ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => polynomial y m + (-1 : ℝ)^m * (y^(m+1) / (m+1 : ℕ))

@[expose] noncomputable def remainder (m : ℕ) (y : ℝ) : ℝ := Real.log (1+y) - polynomial y m

theorem hasDerivAt_polynomial (m : ℕ) (y : ℝ) :
    HasDerivAt (fun z : ℝ => polynomial z m)
      (ExcursionCoefficientAlgebra.logDerivativePoly y m) y := by
  induction m with
  | zero => simpa only [polynomial, ExcursionCoefficientAlgebra.logDerivativePoly] using
      (hasDerivAt_const y (0 : ℝ))
  | succ m ih =>
    have hm : ((m+1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hAdd := ((hasDerivAt_pow (m+1) y).div_const ((m+1 : ℕ) : ℝ)).const_mul ((-1 : ℝ)^m)
    have hCoeff : (-1 : ℝ)^m *
        (((m+1 : ℕ) : ℝ) * y^((m+1)-1) / ((m+1 : ℕ) : ℝ)) = (-y)^m := by
      rw [Nat.add_sub_cancel, mul_comm ((m+1 : ℕ) : ℝ), mul_div_cancel_right₀ _ hm, ← mul_pow]
      congr 1
      ring
    rw [hCoeff] at hAdd
    rw [ExcursionCoefficientAlgebra.logDerivativePoly]
    have hfun : (fun z : ℝ => polynomial z (m+1)) =
        (fun z => polynomial z m) + (fun z => (-1 : ℝ)^m * (z^(m+1) / (m+1 : ℕ))) := by
      funext z
      rw [Pi.add_apply, polynomial]
    rw [hfun]
    exact ih.add hAdd

theorem hasDerivAt_signed_remainder (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (fun z => (-1 : ℝ)^m * remainder m z) (y^m/(1+y)) y := by
  have hn : 1+y ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one hy).ne'
  have hInner : HasDerivAt (fun z : ℝ => 1+z) 1 y := by
    simpa using (hasDerivAt_id y).const_add (1 : ℝ)
  have hLog : HasDerivAt (fun z : ℝ => Real.log (1+z)) (1/(1+y)) y := by
    simpa [one_div] using hInner.log hn
  have h := (hLog.sub (hasDerivAt_polynomial m y)).const_mul ((-1 : ℝ)^m)
  have hs : (-1 : ℝ)^m * (-y)^m = y^m := by
    rw [← mul_pow]; ring
  rw [ExcursionCoefficientAlgebra.log_derivative_remainder y m hn, ← mul_div_assoc, hs] at h
  exact h

theorem signed_remainder_eq_intervalIntegral (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (-1 : ℝ)^m * remainder m y = ∫ t in 0..y, t^m/(1+t) := by
  have hc : ContinuousOn (fun t : ℝ => t^m/(1+t)) (Icc 0 y) :=
    (continuous_pow m).continuousOn.div (continuous_const.add continuous_id).continuousOn
      (fun _ ht => (add_pos_of_pos_of_nonneg zero_lt_one ht.1).ne')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_signed_remainder m ((uIcc_of_le hy ▸ ht).1))
    (hc.intervalIntegrable_of_Icc hy)
  have hzero : ∀ n, polynomial 0 n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [polynomial, ih]
  have hz := hzero m
  simpa only [remainder, add_zero, Real.log_one, hz, sub_self, mul_zero, sub_zero] using h.symm

theorem signed_remainder_eq_Ioo (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (-1 : ℝ)^m * remainder m y = ∫ t in Ioo 0 y, t^m/(1+t) := by
  rw [signed_remainder_eq_intervalIntegral m hy, intervalIntegral.integral_of_le hy,
    integral_Ioc_eq_integral_Ioo]

end ExcursionLogRemainderFTC
