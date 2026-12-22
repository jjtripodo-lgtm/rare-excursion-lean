module

public import RareExcursionComposition
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace ExcursionCoupling
open RareExcursionComposition

noncomputable def F (a t y : ℝ) : ℝ := a * (t+y) / (1+y)

/-- The exact synchronous one-step contraction for the original forced map,
including zero multipliers. -/
theorem step_lipschitz {a t x y : ℝ}
    (ha : 0 ≤ a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |F a t x - F a t y| ≤ a * |x-y| := by
  have hx' : 0 < 1 + x := by positivity
  have hy' : 0 < 1 + y := by positivity
  have hdiff : F a t x - F a t y =
      a * (1-t) * (x-y) / ((1+x)*(1+y)) := by
    unfold F
    field_simp [hx'.ne', hy'.ne']
    ring
  rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr ht1),
    abs_of_pos (mul_pos hx' hy')]
  have hD : 1 ≤ (1+x)*(1+y) := by nlinarith [mul_nonneg hx hy]
  exact (div_le_self (by positivity) hD).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg ha ht0] : a*(1-t) ≤ a) (abs_nonneg _))

/-- The finite-depth synchronous coupling used by the order-of-limits step. -/
theorem forced_synchronous {A : ℕ → ℝ} (hA : ∀ i, 0 ≤ A i) {t x y : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    |forced A t x n - forced A t y n| ≤ prod A n * |x-y| := by
  induction n with
  | zero => simp [forced, prod]
  | succ n ih =>
    rw [prod]
    calc
      _ ≤ A n * |forced A t x n - forced A t y n| :=
        step_lipschitz (hA n) ht0 ht1
          (forced_nonneg A hA ht0 hx n) (forced_nonneg A hA ht0 hy n)
      _ ≤ A n * (prod A n * |x-y|) := mul_le_mul_of_nonneg_left ih (hA n)
      _ = _ := (mul_assoc _ _ _).symm

end ExcursionCoupling
