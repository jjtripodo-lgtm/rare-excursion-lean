module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Real-exponent pointwise finite terminal tilt factorization.
The caller supplies the literal finite positive path product and nonnegative partial sum.
This does not define or assume a probability tilt, finite expectation, or renewal law.
Source-only pending independent replay. -/

namespace ExcursionRealMomentGap

theorem real_terminal_gap_of_pos {d p k : ℝ} (hd : 0 ≤ d) (hp : 0 < p) :
    (d+p)^k - d^k = p^k * ((1+d/p)^k - (d/p)^k) := by
  have hx : 0 ≤ d/p := div_nonneg hd hp.le
  have hy : 0 ≤ 1+d/p := add_nonneg zero_le_one hx
  have hd' : p * (d/p) = d := by
    rw [mul_comm, div_mul_cancel₀ _ hp.ne']
  have hdp : p*(1+d/p) = d+p := by
    rw [mul_add, mul_one, hd', add_comm]
  calc
    (d+p)^k - d^k = (p*(1+d/p))^k - (p*(d/p))^k := by rw [hdp, hd']
    _ = p^k*(1+d/p)^k - p^k*(d/p)^k := by
      rw [Real.mul_rpow hp.le hy, Real.mul_rpow hp.le hx]
    _ = _ := by ring

theorem real_terminal_gap_of_zero (d k : ℝ) :
    (d+0)^k - d^k = 0 := by simp

end ExcursionRealMomentGap
