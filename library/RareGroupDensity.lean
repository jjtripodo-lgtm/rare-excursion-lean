module

public import RareGroupAccepted
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators
namespace RareGroupDensity
open RareGroupAccepted RareAttemptSeparation

theorem accepted_subset_allowed {G : Finset ℕ} (st : ℕ → Bool) (len : ℕ → ℕ) (n : ℕ) :
    accepted (fun i => if i ∈ G then st i else false) len n ⊆ G := by
  intro i hi
  have ht := (accepted_is_earlier_attempt _ len i n hi).2
  by_contra hn
  simp [hn] at ht

theorem accepted_feasible (st : ℕ → Bool) (len : ℕ → ℕ) (n : ℕ) :
    ∀ i ∈ accepted st len n, openAt (accepted st len n) len i := by
  induction n with
  | zero => simp [accepted]
  | succ n ih =>
    classical
    rw [accepted]
    split
    next he =>
      intro i hi j hj hji
      rcases Finset.mem_insert.mp hi with e | hi
      · subst i
        rcases Finset.mem_insert.mp hj with e | hj
        · subst j; omega
        · exact he.2 j hj
      · rcases Finset.mem_insert.mp hj with e | hj
        · subst j
          have hlt := (accepted_is_earlier_attempt st len i n hi).1
          omega
        · exact ih i hi j hj hji
    next => exact ih

noncomputable def weight (a : ℝ≥0∞) (G S : Finset ℕ) (len : ℕ → ℕ) : ℝ≥0∞ := by
  classical
  exact if ∀ i ∈ S, openAt S len i then a^S.card * (1-a)^(free G S len).card else 0

theorem accepted_event_meas {Ω : Type*} [MeasurableSpace Ω]
    (start : ℕ → Ω → Bool) (hm : ∀ i, Measurable (start i))
    {G S : Finset ℕ} (len : ℕ → ℕ) {n : ℕ}
    (hG : G ⊆ Finset.range n) (hS : S ⊆ G) :
    MeasurableSet {w | accepted (fun i => if i∈G then start i w else false) len n = S} := by
  classical
  by_cases h : ∀ i ∈ S, openAt S len i
  · have he : {w | accepted (fun i => if i∈G then start i w else false) len n = S} =
        (⋂ i ∈ S, start i ⁻¹' ({true}:Set Bool)) ∩
          (⋂ i ∈ free G S len, start i ⁻¹' ({false}:Set Bool)) := by
      ext w
      simp only [mem_ofPred_eq, accepted_eq_iff hG hS h, mem_inter_iff, mem_iInter,
        mem_preimage, mem_singleton_iff]
    rw [he]
    exact (MeasurableSet.biInter (Finset.countable_toSet S) fun i _ =>
      (hm i) (measurableSet_singleton true)).inter
      (MeasurableSet.biInter (Finset.countable_toSet (free G S len)) fun i _ =>
        (hm i) (measurableSet_singleton false))
  · have he : {w | accepted (fun i => if i∈G then start i w else false) len n = S} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w e
      exact h (e ▸ accepted_feasible _ len n)
    rw [he]
    exact MeasurableSet.empty

theorem actual_mass {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (start : ℕ → Ω → Bool) (hm : ∀ i, Measurable (start i)) (hi : iIndepFun start ρ)
    (a : ℝ≥0∞) (ha : ∀ i, ρ (start i ⁻¹' {true}) = a)
    {G S : Finset ℕ} (len : ℕ → ℕ) {n : ℕ}
    (hG : G ⊆ Finset.range n) (hS : S ⊆ G) :
    ρ {w | accepted (fun i => if i∈G then start i w else false) len n = S} =
      weight a G S len := by
  classical
  unfold weight
  split
  next h => exact exact_accepted_mass ρ start hm hi a ha hG hS h
  next h =>
    have he : {w | accepted (fun i => if i∈G then start i w else false) len n = S} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w e
      exact h (e ▸ accepted_feasible _ len n)
    rw [he, measure_empty]

/-- Conditional on a fixed mark vector, an arbitrary observation likelihood
or event kernel is averaged over the actual greedily accepted visits. The
unobserved labels are summed out, with exact Bernoulli failure factors. -/
theorem density_given_marks {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (start : ℕ → Ω → Bool) (hm : ∀ i, Measurable (start i)) (hi : iIndepFun start ρ)
    (a : ℝ≥0∞) (ha : ∀ i, ρ (start i ⁻¹' {true}) = a)
    {G : Finset ℕ} (len : ℕ → ℕ) {n : ℕ}
    (hG : G ⊆ Finset.range n) (emit : Finset ℕ → ℝ≥0∞) :
    (∫⁻ w, emit (accepted (fun i => if i∈G then start i w else false) len n) ∂ρ) =
      ∑ S ∈ G.powerset, weight a G S len * emit S := by
  classical
  let T (w : Ω) := accepted (fun i => if i∈G then start i w else false) len n
  let E (S : Finset ℕ) := {w | T w = S}
  have mE (S : Finset ℕ) (hS : S ∈ G.powerset) : MeasurableSet (E S) :=
    accepted_event_meas start hm len hG (Finset.mem_powerset.mp hS)
  have he (w : Ω) : emit (T w) = ∑ S ∈ G.powerset, (E S).indicator (fun _ => emit S) w := by
    symm
    rw [Finset.sum_eq_single (T w)]
    · exact indicator_of_mem rfl _
    · intro S _ hn
      exact indicator_of_notMem (show w ∉ E S from fun e => hn (Eq.symm (show T w = S from e))) _
    · intro hn
      exact False.elim (hn (Finset.mem_powerset.mpr (accepted_subset_allowed _ len n)))
  change (∫⁻ w, emit (T w) ∂ρ) = _
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun S hS => (measurable_const.indicator (mE S hS)))]
  apply Finset.sum_congr rfl
  intro S hS
  rw [lintegral_indicator_const (mE S hS),mul_comm]
  exact congrArg (· * emit S) (actual_mass ρ start hm hi a ha len hG (Finset.mem_powerset.mp hS))

/-- Averaging over independent finite mark vectors, followed by a finite
rearrangement. Applies to capped geometric marks with zero weights allowed. -/
theorem finite_marked_density {Ω Γ : Type*} [Fintype Γ] [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (start : ℕ → Ω → Bool) (hm : ∀ i, Measurable (start i)) (hi : iIndepFun start ρ)
    (a : ℝ≥0∞) (ha : ∀ i, ρ (start i ⁻¹' {true}) = a)
    {G : Finset ℕ} (len : Γ → ℕ → ℕ) {n : ℕ}
    (hG : G ⊆ Finset.range n) (markWeight : Γ → ℝ≥0∞)
    (emit : Γ → Finset ℕ → ℝ≥0∞) :
    (∑ m, markWeight m *
      (∫⁻ w, emit m (accepted (fun i => if i∈G then start i w else false) (len m) n) ∂ρ)) =
      ∑ S ∈ G.powerset, ∑ m, markWeight m * weight a G S (len m) * emit m S := by
  simp_rw [density_given_marks ρ start hm hi a ha _ hG, Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_comm

end RareGroupDensity
