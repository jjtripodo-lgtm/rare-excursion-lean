module

public import RareGroupDensity
public import RareGroupProductNorm
public import Mathlib.Data.Finset.Max

@[expose] public section

open scoped BigOperators
namespace RareGroupWindows
open RareGroupAccepted

def next (S : Finset ℕ) (n i : ℕ) : ℕ :=
  (insert n (S.filter (i < ·))).min' ⟨n, Finset.mem_insert_self _ _⟩

theorem next_le_end (S : Finset ℕ) (n i : ℕ) : next S n i ≤ n :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem next_le_next_member {S : Finset ℕ} (n : ℕ) {i j : ℕ} (hj : j ∈ S) (hij : i<j) :
    next S n i ≤ j :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hj,hij⟩))

theorem next_lt_cases {S : Finset ℕ} {n i : ℕ} :
    next S n i = n ∨ next S n i ∈ S ∧ i < next S n i := by
  have hmem := Finset.min'_mem (insert n (S.filter (i < ·))) ⟨n, Finset.mem_insert_self _ _⟩
  simpa only [next, Finset.mem_insert, Finset.mem_filter] using hmem

def window (S : Finset ℕ) (n : ℕ) (i : S) : Type := Fin (next S n i-i)

def address (S : Finset ℕ) (n : ℕ) (z : (i : S) × window S n i) : ℕ :=
  z.1.val+z.2.val

theorem address_lt_next {S : Finset ℕ} {n : ℕ} (z : (i : S) × window S n i) :
    address S n z < next S n z.1 := by
  have h : z.2.val < next S n z.1-z.1 := z.2.isLt
  unfold address
  omega

/-- Pre-next-start windows are pairwise disjoint, including all possible
lengths admitted to the envelope. This is joint, not pairwise, independence
when passed to RareGroupProductNorm.independent_windows. -/
theorem address_injective (S : Finset ℕ) (n : ℕ) :
    Function.Injective (address S n) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  rcases lt_trichotomy i.val k.val with hlt | he | hgt
  · have h₁ := (address_lt_next ⟨i,j⟩).trans_le (next_le_next_member n k.prop hlt)
    dsimp [address] at h h₁
    omega
  · have e : i=k := Subtype.ext he
    subst k
    have h' : j=l := by
      apply Fin.ext
      simp [address] at h
      exact h
    subst l
    rfl
  · have h₂ := (address_lt_next ⟨k,l⟩).trans_le (next_le_next_member n i.prop hgt)
    dsimp [address] at h h₂
    omega

/-- Feasible marked paths factor into separate local constraints. The
sentinel end is not a new possible start, hence no forced gap there. -/
theorem feasible_iff_next {S : Finset ℕ} {n : ℕ} (hS : S ⊆ Finset.range n) (len : ℕ → ℕ) :
    (∀ j ∈ S, openAt S len j) ↔
      ∀ i ∈ S, next S n i < n → i+len i < next S n i := by
  constructor
  · intro h i hi ht
    rcases next_lt_cases (S := S) (n := n) (i := i) with he | ⟨hj,hij⟩
    · omega
    · exact h _ hj _ hi hij
  · intro h j hj i hi hij
    have hnext := next_le_next_member n hj hij
    have hjn := Finset.mem_range.mp (hS hj)
    exact (h i hi (hnext.trans_lt hjn)).trans_le hnext

theorem length_fits_window {S : Finset ℕ} {n : ℕ} (hS : S ⊆ Finset.range n)
    (len : ℕ → ℕ) (hL : ∀ i ∈ S, i+len i ≤ n)
    (h : ∀ j ∈ S, openAt S len j) (i : S) :
    len i ≤ next S n i-i := by
  rcases lt_or_eq_of_le (next_le_end S n i) with hn | hn
  · have hf := feasible_iff_next hS len |>.mp h i i.prop hn
    omega
  · have := hL i i.prop
    omega

end RareGroupWindows
