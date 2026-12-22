module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.Push

@[expose] public section

/-! The exact convergent stock Beta integral and the noninteger sign convention.
This compact-interval identity does not itself prove change of variables to the
positive half-line, the halo integrability estimates, or integration by parts.
Source-only until independent replay. -/

namespace ExcursionBetaReflection

theorem beta_reflection {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1) :
    Complex.betaIntegral (x : ℂ) (1 - (x : ℂ)) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (x : ℂ)) := by
  have hx : 0 < (x : ℂ).re := by simpa using h₀
  have hy : 0 < (1 - (x : ℂ)).re := by
    simpa only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] using sub_pos.mpr h₁
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hx hy]
  have hs : (x : ℂ) + (1 - (x : ℂ)) = 1 := by ring
  rw [hs, Complex.Gamma_one, div_one, Complex.Gamma_mul_Gamma_one_sub]

theorem reflection_sign (m : ℕ) (k : ℝ) :
    Real.sin (Real.pi * ((m : ℝ) + 1 - k)) =
      (-1 : ℝ)^m * Real.sin (Real.pi*k) := by
  have h : Real.pi * ((m : ℝ) + 1 - k) = ((m+1 : ℕ) : ℝ)*Real.pi - Real.pi*k := by
    push_cast
    ring
  rw [h, Real.sin_nat_mul_pi_sub, pow_succ]
  ring

end ExcursionBetaReflection
