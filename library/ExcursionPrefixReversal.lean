module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fin.Rev

@[expose] public section

/-! The pointwise finite-path reversal used by the excursion tilted-moment law.
No new probabilistic or analytic result. Source-only pending serial replay. -/

open scoped BigOperators

namespace ExcursionPrefixReversal

variable {K : Type*} [Field K] {n : ℕ}

def total (a : Fin n → K) : K := ∏ i, a i

/-- The zeroth prefix is present, but the full prefix is excluded. -/
def prefixSum (a : Fin n → K) : K :=
  ∑ j, ∏ i ∈ (Finset.univ.filter fun i : Fin n => i < j), a i

/-- The full prefix is present, but the zeroth prefix is excluded. -/
def inversePrefixSum (a : Fin n → K) : K :=
  ∑ j, (∏ i ∈ (Finset.univ.filter fun i : Fin n => i ≤ j), a i)⁻¹

theorem reverse_prefix_set (j : Fin n) :
    (Finset.univ.filter (fun i : Fin n => i ≤ j.rev)).map
        (Fin.revPerm : Equiv.Perm (Fin n)).toEmbedding =
      Finset.univ.filter (fun i : Fin n => j ≤ i) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply, Fin.revPerm_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa using (Fin.rev_le_rev.mpr hi)
  · intro hx
    exact ⟨x.rev, Fin.rev_le_rev.mpr hx, Fin.rev_rev x⟩

theorem suffix_as_reversed_prefix (a : Fin n → K) (j : Fin n) :
    (∏ i ∈ (Finset.univ.filter fun i : Fin n => j ≤ i), a i) =
      ∏ i ∈ (Finset.univ.filter fun i : Fin n => i ≤ j.rev), a i.rev := by
  simpa only [Finset.prod_map, Equiv.toEmbedding_apply, Fin.revPerm_apply] using
    (congrArg (fun s : Finset (Fin n) => ∏ i ∈ s, a i) (reverse_prefix_set j)).symm

theorem prefix_div_total (a : Fin n → K) (ha : ∀ i, a i ≠ 0) (j : Fin n) :
    (∏ i ∈ (Finset.univ.filter fun i : Fin n => i < j), a i) / total a =
      (∏ i ∈ (Finset.univ.filter fun i : Fin n => i ≤ j.rev), a i.rev)⁻¹ := by
  rw [← suffix_as_reversed_prefix]
  have hsplit :
      (∏ i ∈ (Finset.univ.filter fun i : Fin n => i < j), a i) *
        (∏ i ∈ (Finset.univ.filter fun i : Fin n => j ≤ i), a i) = total a := by
    simpa only [total, not_lt] using
      Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i < j) a
  have hnz : (∏ i ∈ (Finset.univ.filter fun i : Fin n => i < j), a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => ha i
  rw [← hsplit, div_mul_cancel_left₀ hnz]

/-- Literal entry-stage identity D_n/P_n = S_n on the reversed path. This
statement includes n=0 (the empty products and sums need no special case). -/
theorem prefixSum_div_total_eq_inversePrefixSum_rev (a : Fin n → K)
    (hp : total a ≠ 0) :
    prefixSum a / total a = inversePrefixSum (fun i => a i.rev) := by
  have hp' := Finset.prod_ne_zero_iff.mp (show (∏ i, a i) ≠ 0 from hp)
  have ha : ∀ i, a i ≠ 0 := fun i => hp' i (Finset.mem_univ i)
  unfold prefixSum inversePrefixSum
  rw [Finset.sum_div]
  apply Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin n))
  intro j
  exact prefix_div_total a ha j

end ExcursionPrefixReversal
