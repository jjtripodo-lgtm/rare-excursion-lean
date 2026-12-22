module

public import RareAttemptSplitBudget

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace RareGroupAccepted
open RareAttemptSeparation

def openAt (S : Finset ℕ) (len : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ j ∈ S, j < i → j + len j < i

noncomputable def free (G S : Finset ℕ) (len : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (G \ S).filter (openAt S len)

private theorem accepted_mono (st : ℕ → Bool) (len : ℕ → ℕ) :
    Monotone (accepted st len) := by
  classical
  apply monotone_nat_of_le_succ
  intro n
  rw [accepted]
  split
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

private theorem accepted_prefix (st : ℕ → Bool) (len : ℕ → ℕ) {m n : ℕ}
    (hm : m ≤ n) : (accepted st len n).filter (· < m) = accepted st len m := by
  classical
  induction n with
  | zero =>
    have : m = 0 := by omega
    simp [this, accepted]
  | succ n ih =>
    by_cases h : m ≤ n
    · rw [accepted]
      split
      next =>
        ext i
        simp only [Finset.mem_filter, Finset.mem_insert, ← ih h]
        constructor
        · rintro ⟨rfl | hn, hi⟩
          · omega
          · exact ⟨hn,hi⟩
        · rintro ⟨hn,hi⟩
          exact ⟨Or.inr hn,hi⟩
      next => exact ih h
    · have : m=n+1 := by omega
      subst m
      exact Finset.filter_eq_self.mpr fun i h =>
        (accepted_is_earlier_attempt st len i _ h).1

private theorem local_rule (st : ℕ → Bool) (len : ℕ → ℕ) {n i : ℕ} (hi : i<n) :
    i ∈ accepted st len n ↔ st i = true ∧ openAt (accepted st len n) len i := by
  classical
  have hp : (accepted st len n).filter (· < i+1) = accepted st len (i+1) :=
    accepted_prefix st len (Nat.succ_le_of_lt hi)
  have hq : (accepted st len n).filter (· < i) = accepted st len i :=
    accepted_prefix st len hi.le
  have he : i ∈ accepted st len n ↔ i ∈ accepted st len (i+1) := by
    rw [← hp, Finset.mem_filter]
    simp
  have hOpen : (∀ j ∈ accepted st len i, j+len j < i) ↔
      openAt (accepted st len n) len i := by
    rw [← hq]
    simp [openAt, Finset.mem_filter, and_imp]
  rw [he,accepted]
  have hi0 : i ∉ accepted st len i := fun h =>
    (Nat.lt_irrefl i) ((accepted_is_earlier_attempt st len i i h).1)
  simp only [hOpen]
  split <;> simp_all

/-- A given feasible marked accepted set fixes exactly the attempted starts
in that set and the failed attempts at unblocked positions. Blocked coins
are genuinely marginalized, not required to fail. -/
theorem accepted_eq_iff {G S : Finset ℕ} {len : ℕ → ℕ} {n : ℕ}
    (hG : G ⊆ Finset.range n) (hS : S ⊆ G)
    (hfeas : ∀ i ∈ S, openAt S len i) (start : ℕ → Bool) :
    accepted (fun i => if i ∈ G then start i else false) len n = S ↔
      (∀ i ∈ S, start i = true) ∧ (∀ i ∈ free G S len, start i = false) := by
  classical
  let st := fun i => if i ∈ G then start i else false
  change accepted st len n = S ↔ _
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h' := (accepted_is_earlier_attempt st len i n (h.symm ▸ hi)).2
      simpa [st, hS hi] using h'
    · have hmem := Finset.mem_filter.mp (show i ∈ (G \ S).filter (openAt S len) from hi)
      have hd := Finset.mem_sdiff.mp hmem.1
      have hi' := Finset.mem_range.mp (hG hd.1)
      have hr := local_rule st len hi'
      rw [h] at hr
      cases hs : start i with
      | false => rfl
      | true =>
        apply False.elim
        exact hd.2 (hr.mpr ⟨by simp [st, hd.1, hs],hmem.2⟩)
  · rintro ⟨ht,hf⟩
    have he (r : ℕ) (hr : r ≤ n) :
        accepted st len r = S.filter (· < r) := by
      induction r with
      | zero => simp [accepted]
      | succ r ih =>
        classical
        rw [accepted,ih (by omega)]
        have hOpen : (∀ j ∈ S.filter (· < r), j+len j < r) ↔ openAt S len r := by
          simp [openAt, Finset.mem_filter, and_imp]
        have hrule : st r = true ∧ openAt S len r ↔ r ∈ S := by
          constructor
          · rintro ⟨hs,ho⟩
            by_contra hn
            by_cases hg : r ∈ G
            · have hfree : r ∈ free G S len :=
                Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hg,hn⟩,ho⟩
              simp [st,hg,hf r hfree] at hs
            · simp [st,hg] at hs
          · intro h
            exact ⟨by simp [st, hS h, ht r h], hfeas r h⟩
        have hrule' : (st r = true ∧ ∀ j ∈ S.filter (· < r), j+len j < r) ↔ r ∈ S :=
          (and_congr_right fun _ => hOpen).trans hrule
        by_cases hs : r ∈ S
        · rw [ite_eq_left (hrule'.mpr hs)]
          ext i
          simp only [Finset.mem_insert,Finset.mem_filter]
          constructor
          · rintro (rfl | ⟨hi,hl⟩)
            · exact ⟨hs,by omega⟩
            · exact ⟨hi,by omega⟩
          · rintro ⟨hi,hl⟩
            by_cases hn : i = r
            · exact Or.inl hn
            · exact Or.inr ⟨hi,by omega⟩
        · rw [ite_eq_right (fun h => hs (hrule'.mp h))]
          ext i
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hi,hl⟩
            exact ⟨hi,by omega⟩
          · rintro ⟨hi,hl⟩
            have hn : i ≠ r := fun eq => hs (eq ▸ hi)
            exact ⟨hi,by omega⟩
    rw [he n le_rfl]
    exact Finset.filter_eq_self.mpr fun i hi => Finset.mem_range.mp (hG (hS hi))

theorem exact_accepted_mass {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (start : ℕ → Ω → Bool) (hm : ∀ i, Measurable (start i)) (hi : iIndepFun start ρ)
    (a : ℝ≥0∞) (ha : ∀ i, ρ (start i ⁻¹' {true}) = a)
    {G S : Finset ℕ} {len : ℕ → ℕ} {n : ℕ}
    (hG : G ⊆ Finset.range n) (hS : S ⊆ G)
    (hfeas : ∀ i ∈ S, openAt S len i) :
    ρ {w | accepted (fun i => if i ∈ G then start i w else false) len n = S} =
      a^S.card * (1-a)^(free G S len).card := by
  classical
  let F := free G S len
  let b (i : ℕ) : Bool := decide (i ∈ S)
  have hdisj : Disjoint S F := Finset.disjoint_left.mpr (fun i hs hf =>
    ((Finset.mem_sdiff.mp (Finset.mem_filter.mp (show i ∈ (G \ S).filter (openAt S len) from hf)).1).2 hs))
  have hf (i : ℕ) : ρ (start i ⁻¹' {false}) = 1-a := by
    have he : start i ⁻¹' ({false}:Set Bool) = (start i ⁻¹' ({true}:Set Bool))ᶜ := by
      ext w
      cases h : start i w <;> simp [h]
    rw [he, measure_compl, measure_univ, ha]
    · exact (hm i) (measurableSet_singleton true)
    · exact measure_ne_top _ _
  have e : {w | accepted (fun i => if i ∈ G then start i w else false) len n = S} =
      ⋂ i ∈ S ∪ F, start i ⁻¹' {b i} := by
    ext w
    rw [mem_ofPred_eq, accepted_eq_iff hG hS hfeas]
    simp only [mem_iInter, mem_preimage, mem_singleton_iff, Finset.mem_union]
    constructor
    · rintro ⟨ht'',hf''⟩ i (hs | hfmem)
      · simpa [b,hs] using ht'' i hs
      · have hn : i ∉ S := fun hs => Finset.disjoint_left.mp hdisj hs hfmem
        simpa [b,hn] using hf'' i hfmem
    · intro h
      refine ⟨fun i hs => ?_,fun i hf' => ?_⟩
      · simpa [b,hs] using h i (Or.inl hs)
      · have hn : i ∉ S := fun hs => Finset.disjoint_left.mp hdisj hs hf'
        simpa [b,hn] using h i (Or.inr hf')
  rw [e, hi.measure_inter_preimage_eq_mul (S ∪ F) (fun _ _ => measurableSet_singleton _),
    Finset.prod_union hdisj]
  congr 1
  · exact Finset.prod_eq_pow_card (fun i hs => by simpa [b,hs] using ha i)
  · exact Finset.prod_eq_pow_card (fun i hf' => by
      have hn : i ∉ S := fun hs => Finset.disjoint_left.mp hdisj hs hf'
      simpa [b,hn] using hf i)

end RareGroupAccepted
