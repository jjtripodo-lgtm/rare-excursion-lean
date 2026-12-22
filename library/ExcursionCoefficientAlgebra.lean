module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring

public section

/-! Finite algebra behind the direct halo coefficient refactor.
Source only; no analytic Beta/Gamma, tail renewal, or claimed Lean replay. -/

open scoped BigOperators

namespace ExcursionCoefficientAlgebra

section Ring

variable {R : Type*} [CommRing R]

/-- Exact finite telescoping with the sign convention of the pressure coboundary. -/
theorem sum_successive_gap (f : ℕ → R) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f (i + 1) - f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- A quotient-free form of the derivative of the degree-n log corrector.
Here `logDerivativePoly n w` represents Σ_{i<n} (-w)^i. -/
@[expose] def logDerivativePoly (w : R) : ℕ → R
  | 0 => 0
  | n + 1 => logDerivativePoly w n + (-w)^n

theorem log_derivative_remainder_num (w : R) (n : ℕ) :
    1 - (1 + w) * logDerivativePoly w n = (-w)^n := by
  induction n with
  | zero => simp [logDerivativePoly]
  | succ n ih =>
      calc
        _ = (1 - (1+w) * logDerivativePoly w n) - (1+w)*(-w)^n := by
          simp only [logDerivativePoly]
          ring
        _ = (-w)^n * (-w) := by rw [ih]; ring
        _ = _ := (pow_succ _ _).symm

/-- Allocate no infinite moment by cancelling the finite corrections before averaging. -/
theorem cancel_weighted
    {ι : Type*} (s : Finset ι) (h m X Y : ι → R)
    (hd : ∀ i ∈ s, m i * X i = Y i) :
    (∑ i ∈ s, h i * (m i * X i - Y i)) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [hd i hi, sub_self, mul_zero]

/-- Common finite normalized gap reconstructed without separate divergent limits. -/
theorem ratio_gap (p a b : R) (n : ℕ) :
    (p*a)^n - (p*b)^n = p^n * (a^n - b^n) := by
  rw [mul_pow, mul_pow, mul_sub]

end Ring

section Field
variable {K : Type*} [Field K]

/-- The derivative remainder after dividing by the genuine denominator. -/
theorem log_derivative_remainder (w : K) (n : ℕ) (hd : 1+w ≠ 0) :
    (1 : K)/(1+w) - logDerivativePoly w n = (-w)^n/(1+w) := by
  apply (eq_div_iff hd).2
  calc
    _ = (1 : K)/(1+w) * (1+w) - logDerivativePoly w n * (1+w) := by ring
    _ = 1 - (1+w)*logDerivativePoly w n := by
      rw [div_mul_cancel₀ _ hd, mul_comm (logDerivativePoly w n) (1+w)]
    _ = _ := log_derivative_remainder_num w n

/-- Exact transport of polynomial vanishing order through the projective substitution.
No limit, convergence, or coefficient uniqueness is part of this statement. -/
theorem halo_order_transport (s z : K) (n : ℕ) (f g : K → K)
    (hfg : ∀ x, f x = x^n * g x) :
    f (z/(1+s*z)) = z^n * (g (z/(1+s*z))/(1+s*z)^n) := by
  rw [hfg, div_pow, div_mul_eq_mul_div, mul_div_assoc]

end Field


end ExcursionCoefficientAlgebra
