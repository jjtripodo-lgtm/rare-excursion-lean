module

public import ExcursionPrefixReversal
public import ExcursionRealMomentGap
public import ExcursionFiniteTiltReversal
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! Exact finite-support tilted excursion gap at every finite path length.
Candidate pending serial replay. No renewal, infinite-support approximation,
or asymptotic convergence is asserted. -/

open scoped BigOperators

namespace ExcursionFiniteTiltedMoment
open ExcursionPrefixReversal

theorem prod_rpow_nonnegative {I : Type*} (s : Finset I) (v : I → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) (k : ℝ) :
    (∏ i ∈ s, v i)^k = ∏ i ∈ s, (v i)^k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | @insert i s hi ih =>
      have his : ∀ j ∈ s, 0 ≤ v j := fun j hj => hv j (Finset.mem_insert_of_mem hj)
      have hp : 0 ≤ ∏ j ∈ s, v j := Finset.prod_nonneg his
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        Real.mul_rpow (hv i (Finset.mem_insert_self i s)) hp, ih his]

/-- Identity for weighted sums, without requiring normalizers to be 1.
Their probability interpretation adds the optional normalization below. -/
theorem finite_weighted_excursion_identity {n : ℕ} {A : Type*} [Fintype A]
    (p a : A → ℝ) (k : ℝ) (hk : 0 < k) (ha : ∀ z, 0 ≤ a z) :
    (∑ ω : Fin n → A,
      (∏ i, p (ω i)) *
        ((prefixSum (a ∘ ω) + total (a ∘ ω))^k - (prefixSum (a ∘ ω))^k)) =
    ∑ ω : Fin n → A,
      (∏ i, p (ω i)*(a (ω i))^k) *
        ((1 + inversePrefixSum (a ∘ ω))^k - (inversePrefixSum (a ∘ ω))^k) := by
  let g : (Fin n → A) → ℝ := fun ω =>
    (1 + inversePrefixSum (a ∘ ω))^k - (inversePrefixSum (a ∘ ω))^k
  change _ = ∑ ω : Fin n → A, (∏ i, p (ω i)*(a (ω i))^k) * g ω
  rw [← ExcursionFiniteTiltReversal.iid_kappa_weighted_path_reversal p a k g]
  apply Finset.sum_congr rfl
  intro ω _
  let v : Fin n → ℝ := a ∘ ω
  let d := prefixSum v
  let P := total v
  let B : ℝ := ∏ i, p (ω i)
  have hd : 0 ≤ d := by
    unfold d prefixSum
    exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => ha (ω i)
  have hp : 0 ≤ P := by
    unfold P total
    exact Finset.prod_nonneg fun i _ => ha (ω i)
  have hw : (∏ i, p (ω i)*(a (ω i))^k) = B*P^k := by
    rw [Finset.prod_mul_distrib]
    change B * (∏ i, (v i)^k) = B * (∏ i, v i)^k
    rw [prod_rpow_nonnegative Finset.univ v (fun i _ => ha (ω i)) k]
  change B*((d+P)^k-d^k) = (∏ i, p (ω i)*(a (ω i))^k) * g (fun i => ω i.rev)
  rw [hw]
  rcases hp.eq_or_lt with hp0 | hpPos
  · rw [← hp0, ExcursionRealMomentGap.real_terminal_gap_of_zero,
      Real.zero_rpow hk.ne', mul_zero, zero_mul]
  · rw [ExcursionRealMomentGap.real_terminal_gap_of_pos hd hpPos]
    have hr := prefixSum_div_total_eq_inversePrefixSum_rev v hpPos.ne'
    have hg : ((1 + d/P)^k - (d/P)^k) = g (fun i => ω i.rev) := by
      change ((1 + prefixSum v / total v)^k - (prefixSum v / total v)^k) = _
      exact congrArg (fun x : ℝ => (1+x)^k - x^k) hr
    rw [hg, mul_assoc]

/-- Finite product weights have mass one when their one-letter weights do.
Combined with nonnegative one-letter weights this is the probability case. -/
theorem finite_weight_normalized {n : ℕ} {A : Type*} [Fintype A]
    (w : A → ℝ) (hw : (∑ z, w z) = 1) :
    (∑ ω : Fin n → A, ∏ i, w (ω i)) = 1 := by
  rw [← Fintype.sum_pow w n, hw, one_pow]

end ExcursionFiniteTiltedMoment
