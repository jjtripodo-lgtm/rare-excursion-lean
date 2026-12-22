module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace RareExcursionComposition
def prod (A : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => A n * prod A n
def sum (A : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => sum A n + prod A n
noncomputable def iter (A : ℕ → ℝ) (y : ℝ) : ℕ → ℝ
  | 0 => y
  | n+1 => A n * iter A y n / (1 + iter A y n)
theorem prod_nonneg (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) (n : ℕ) : 0 ≤ prod A n := by
  induction n with
  | zero => simp [prod]
  | succ n ih => exact mul_nonneg (hA n) ih
theorem sum_nonneg (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) (n : ℕ) : 0 ≤ sum A n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => exact add_nonneg ih (prod_nonneg A hA n)
theorem den_pos (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    0 < 1 + sum A n * y :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sum_nonneg A hA n) hy)
theorem normalize_den (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    1 + prod A n * y / (1 + sum A n * y) =
    (1 + sum A (n+1) * y) / (1 + sum A n * y) := by
  have ha := (den_pos A hA hy n).ne'
  calc
    _ = (1 + sum A n * y) / (1 + sum A n * y)
        + prod A n * y / (1 + sum A n * y) := by rw [div_self ha]
    _ = _ := by rw [← add_div, sum]; congr 1; ring
theorem iter_formula (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    iter A y n = prod A n * y / (1 + sum A n * y) := by
  induction n with
  | zero => simp [iter,prod,sum]
  | succ n ih =>
    rw [iter, ih, normalize_den A hA hy n, prod]
    rw [← mul_div_assoc, div_div_div_cancel_right₀ (den_pos A hA hy n).ne', mul_assoc]
theorem one_add_formula (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
   1 + iter A y n = (1 + sum A (n+1) * y) / (1 + sum A n * y) := by
  rw [iter_formula A hA hy n, normalize_den A hA hy n]
theorem log_telescope (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    ∑ i ∈ Finset.range n, Real.log (1 + iter A y i) = Real.log (1 + sum A n * y) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, one_add_formula A hA hy n,
      Real.log_div (den_pos A hA hy (n+1)).ne' (den_pos A hA hy n).ne']
    ring
noncomputable def forced (A : ℕ → ℝ) (t y : ℝ) : ℕ → ℝ
  | 0 => y
  | n+1 => A n * (t + forced A t y n) / (1 + forced A t y n)
def drive (A : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => A n * (1 + drive A n)
theorem forced_nonneg (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) {t y : ℝ}
    (ht : 0 ≤ t) (hy : 0 ≤ y) (n : ℕ) : 0 ≤ forced A t y n := by
  induction n with
  | zero => exact hy
  | succ n ih =>
    exact div_nonneg (mul_nonneg (hA n) (add_nonneg ht ih)) (add_nonneg zero_le_one ih)
theorem forced_affine (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) {t y : ℝ}
    (ht : 0 ≤ t) (hy : 0 ≤ y) (n : ℕ) :
    forced A t y n ≤ t * drive A n + prod A n * y := by
  induction n with
  | zero => simp [forced,drive,prod]
  | succ n ih =>
    rw [forced,drive,prod]
    have hn := forced_nonneg A hA ht hy n
    calc
      _ ≤ A n * (t + forced A t y n) :=
        div_le_self (mul_nonneg (hA n) (add_nonneg ht hn)) (le_add_of_nonneg_right hn)
      _ ≤ A n * (t + (t * drive A n + prod A n * y)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right ih t) (hA n)
      _ = _ := by ring
end RareExcursionComposition
