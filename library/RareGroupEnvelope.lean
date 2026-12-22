module

public import RareGroupWindows
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace RareGroupEnvelope
open RareGroupAccepted RareGroupWindows

def admissible {S : Finset ℕ} (n : ℕ) (i : S) (ℓ : ℕ) : Prop :=
  next S n i < n → (i:ℕ)+ℓ < next S n i

noncomputable def visit {Y : Type*} (r : Y → ℝ) (i ℓ : ℕ) (w : ℕ → Y) :=
  ∏ j ∈ Finset.range ℓ, r (w (i+j))

noncomputable def single {Y L : Type*} [Fintype L] (p : L → ℝ) (len : L → ℕ)
    (r : Y → ℝ) (i : ℕ) (w : ℕ → Y) :=
  ∑ l, p l * visit r i (len l) w

noncomputable def truncate {Y L : Type*} [Fintype L] (p : L → ℝ) (len : L → ℕ)
    (r : Y → ℝ) (S : Finset ℕ) (n : ℕ) (i : S) (w : ℕ → Y) : ℝ := by
  classical
  exact ∑ l, if admissible n i (len l) then p l * visit r i (len l) w else 0

noncomputable def lengthFrom {L : Type*} {S : Finset ℕ} (len : L → ℕ) (f : S → L) :
    ℕ → ℕ := fun i => if hi : i ∈ S then len (f ⟨i,hi⟩) else 0

/-- The accepted-S contribution after marginalizing irrelevant marks. Singleton
components retain the true no-start coefficient; overlapping candidate marks
are dropped, not treated as independent observation functions. -/
noncomputable def component {Y L : Type*} [Fintype L] (p : L → ℝ) (len : L → ℕ)
    (r : Y → ℝ) (a : ℝ) (G S : Finset ℕ) (w : ℕ → Y) : ℝ := by
  classical
  exact ∑ f : S → L, if ∀ j ∈ S, openAt S (lengthFrom len f) j then
    a^S.card * (1-a)^(free G S (lengthFrom len f)).card *
      (∏ i : S, p (f i) * visit r i (len (f i)) w) else 0

theorem single_nonneg {Y L : Type*} [Fintype L] (p : L → ℝ) (hp : ∀ l, 0 ≤ p l)
    (len : L → ℕ) (r : Y → ℝ) (hr : ∀ y, 0 ≤ r y) (i : ℕ) (w : ℕ → Y) :
    0 ≤ single p len r i w :=
  Finset.sum_nonneg fun l _ => mul_nonneg (hp l) (Finset.prod_nonneg fun _ _ => hr _)

theorem truncate_le {Y L : Type*} [Fintype L] (p : L → ℝ) (hp : ∀ l, 0 ≤ p l)
    (len : L → ℕ) (r : Y → ℝ) (hr : ∀ y, 0 ≤ r y)
    (S : Finset ℕ) (n : ℕ) (i : S) (w : ℕ → Y) :
    0 ≤ truncate p len r S n i w ∧ truncate p len r S n i w ≤ single p len r i w := by
  classical
  constructor
  · unfold truncate
    apply Finset.sum_nonneg
    intro l _
    split
    · exact mul_nonneg (hp l) (Finset.prod_nonneg fun _ _ => hr _)
    · exact le_rfl
  · unfold truncate single
    apply Finset.sum_le_sum
    intro l _
    split
    · exact le_rfl
    · exact mul_nonneg (hp l) (Finset.prod_nonneg fun _ _ => hr _)

/-- Dropping no-attempt factors gives a genuine product of disjoint-window
subdensities, not a product of overlapping full candidate densities. -/
theorem component_le {Y L : Type*} [Fintype L] (p : L → ℝ) (hp : ∀ l, 0 ≤ p l)
    (len : L → ℕ) (r : Y → ℝ) (hr : ∀ y, 0 ≤ r y)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (G S : Finset ℕ) (n : ℕ)
    (hS : S ⊆ Finset.range n) (w : ℕ → Y) :
    0 ≤ component p len r a G S w ∧
      component p len r a G S w ≤ a^S.card * ∏ i : S, truncate p len r S n i w := by
  classical
  constructor
  · unfold component
    apply Finset.sum_nonneg
    intro f _
    split
    · exact mul_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg (by linarith) _))
        (Finset.prod_nonneg fun i _ => mul_nonneg (hp (f i)) (Finset.prod_nonneg fun _ _ => hr _))
    · exact le_rfl
  · let g (i : S) (l : L) := if admissible n i (len l) then p l * visit r i (len l) w else 0
    change component p len r a G S w ≤ a^S.card * ∏ i : S, ∑ l : L, g i l
    rw [Fintype.prod_sum, Finset.mul_sum]
    unfold component
    apply Finset.sum_le_sum
    intro f _
    split
    next hf =>
      have he (i : S) : admissible n i (len (f i)) := by
        intro hi
        have h := (feasible_iff_next hS (lengthFrom len f)).mp hf i i.prop hi
        simpa [lengthFrom,i.prop] using h
      have hprod : (∏ i : S, g i (f i)) = ∏ i : S, p (f i) * visit r i (len (f i)) w := by
        apply Finset.prod_congr rfl
        intro i _
        exact ite_eq_left (he i)
      rw [hprod]
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun i _ =>
        mul_nonneg (hp (f i)) (Finset.prod_nonneg fun _ _ => hr _))
      exact mul_le_of_le_one_right (pow_nonneg ha _) (pow_le_one₀ (by linarith) (by linarith))
    next =>
      have hg (i : S) : 0 ≤ g i (f i) := by
        unfold g
        split
        · exact mul_nonneg (hp (f i)) (Finset.prod_nonneg fun _ _ => hr _)
        · exact le_rfl
      exact mul_nonneg (pow_nonneg ha _) (Finset.prod_nonneg fun i _ => hg i)

end RareGroupEnvelope
