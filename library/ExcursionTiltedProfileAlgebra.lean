module

public import ExcursionPrefixReversal
public import RareExcursionLogCoupling
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped BigOperators
namespace ExcursionTiltedProfileAlgebra
open ExcursionPrefixReversal
open RareExcursionComposition

theorem prod_fin (A : ℕ → ℝ) (n : ℕ) :
    prod A n = total (fun j : Fin n => A j) := by
  rw [RareExcursionLogCoupling.prefix_prod, total, Fin.prod_univ_eq_prod_range]

theorem prod_fin_less (A : ℕ → ℝ) (n : ℕ) (j : Fin n) :
    prod A j = ∏ i ∈ Finset.univ.filter (fun i : Fin n => i < j), A i := by
  rw [RareExcursionLogCoupling.prefix_prod]
  symm
  apply Finset.prod_bij (fun i _ => i.val)
  · intro i hi
    simpa using (Finset.mem_filter.mp hi).2
  · intro i _ k _ h
    exact Fin.ext h
  · intro i hi
    have h := Finset.mem_range.mp hi
    exact ⟨⟨i, h.trans j.isLt⟩, by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (show (⟨i,h.trans j.isLt⟩ : Fin n) < j from h), rfl⟩
  · simp

theorem sum_fin (A : ℕ → ℝ) (n : ℕ) :
    sum A n = prefixSum (fun j : Fin n => A j) := by
  have hr : ∀ m, sum A m = ∑ j ∈ Finset.range m, prod A j := by
    intro m
    induction m with
    | zero => simp [sum]
    | succ m ih => rw [sum, ih, Finset.sum_range_succ]
  rw [hr, ← Fin.sum_univ_eq_sum_range, prefixSum]
  exact Finset.sum_congr rfl fun j _ => prod_fin_less A n j

/-- Pointwise transformation of the homogeneous tail weight; zero slopes really contribute zero. -/
theorem normalized_weight (A : ℕ → ℝ) (ha : ∀ j, 0 ≤ A j)
    (n : ℕ) {x κ : ℝ} (hx : 0 < x) (hκ : 0 < κ) :
    x ^ (-κ) * (max (prod A n - x * sum A n) 0) ^ κ =
      (prod A n)^κ * (max (x⁻¹ - inversePrefixSum (fun j : Fin n => A j.rev)) 0)^κ := by
  by_cases hq : prod A n = 0
  · rw [hq, zero_sub, max_eq_right (neg_nonpos.mpr (mul_nonneg hx.le (sum_nonneg A ha n))),
      Real.zero_rpow hκ.ne', mul_zero, zero_mul]
  have hQ := lt_of_le_of_ne (prod_nonneg A ha n) (Ne.symm hq)
  have hid : sum A n / prod A n = inversePrefixSum (fun j : Fin n => A j.rev) := by
    have hq' := hq
    rw [prod_fin] at hq'
    rw [prod_fin, sum_fin, prefixSum_div_total_eq_inversePrefixSum_rev _ hq']
  rw [← hid, Real.rpow_neg hx.le, ← Real.inv_rpow hx.le, ← Real.mul_rpow (inv_nonneg.mpr hx.le)
    (le_max_right _ _), ← Real.mul_rpow hQ.le (le_max_right _ _)]
  congr 1
  rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hx.le), mul_max_of_nonneg _ _ hQ.le, mul_zero, mul_zero]
  congr 1
  field_simp

end ExcursionTiltedProfileAlgebra
