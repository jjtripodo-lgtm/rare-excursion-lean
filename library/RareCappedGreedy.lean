module

public import RareActualRawCap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace RareRawPathLaw

/-- The geometric mark capped at D positive frames: the first failed
continuation offset, or D, whichever occurs first. -/
noncomputable def visitLen {Ω : Type*} (D : ℕ) (hD : 0<D)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (ω : Ω) (k : ℕ) : ℕ :=
  Nat.find (show ∃ l, 0<l ∧ (l=D ∨ coin (k+l,(true,k)) ω=false) from ⟨D,hD,Or.inl rfl⟩)

theorem visitLen_spec {Ω : Type*} (D : ℕ) (hD : 0<D)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (ω : Ω) (k : ℕ) :
    let L := visitLen D hD coin ω k
    0<L ∧ L≤D ∧ (L=D ∨ coin (k+L,(true,k)) ω=false) ∧
      ∀ l, 0<l → l<L → coin (k+l,(true,k)) ω=true := by
  dsimp only [visitLen]
  have hs := Nat.find_spec (H := (show ∃ l, 0<l ∧ (l=D ∨ coin (k+l,(true,k)) ω=false)
    from ⟨D,hD,Or.inl rfl⟩))
  refine ⟨hs.1, Nat.find_min' _ ⟨hD,Or.inl rfl⟩, hs.2, ?_⟩
  intro l hl hlt
  cases h : coin (k+l,(true,k)) ω
  · exact (Nat.find_min _ hlt ⟨hl,Or.inr h⟩).elim
  · rfl

theorem capped_mark_at_active {Ω : Type*} (D : ℕ) (hD : 0<D)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (ω : Ω) (k i : ℕ)
    (hki : k < i) (hi : i ≤ k + visitLen D hD coin ω k) :
    capCoin D coin (i,(true,k)) ω = true ↔ i < k+visitLen D hD coin ω k := by
  let L := visitLen D hD coin ω k
  change i ≤ k+L at hi
  change _ ↔ i < k+L
  obtain ⟨hL,hd,he,hlt⟩ := visitLen_spec D hD coin ω k
  by_cases h : i < k+L
  · have hl : i-k < L := by omega
    have hlD : ¬ D ≤ i-k := by omega
    have hc := hlt (i-k) (by omega) hl
    rw [Nat.add_sub_of_le hki.le] at hc
    simp [capCoin,hlD,h,hc]
  · have hij : i=k+L := le_antisymm hi (le_of_not_gt h)
    subst i
    change L=D ∨ coin (k+L,(true,k)) ω=false at he
    cases he with
    | inl e => simp [capCoin,e]
    | inr e => simp [capCoin, e]

end RareRawPathLaw


namespace RareRawPathLaw
open RareAdaptiveAttempts RareAttemptSeparation

theorem capped_greedy_invariant {Ω : Type*} (D : ℕ) (hD : 0<D)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (ω : Ω) (n : ℕ) :
    let st (j : ℕ) := coin (j,(false,0)) ω
    let len (j : ℕ) := visitLen D hD coin ω j
    let b := draw (capCoin D coin) (markSelect false) ω n
    let A := accepted st len n
    let k := origin false n b
    (active false b = true → k∈A ∧ n≤k+len k ∧
      ∀ j ∈ A, j≠k → j+len j<n) ∧
    (active false b = false → ∀ j∈A, j+len j<n) := by
  classical
  let st (j : ℕ) := coin (j,(false,0)) ω
  let len (j : ℕ) := visitLen D hD coin ω j
  dsimp only
  induction n with
  | zero => simp [active,accepted]
  | succ n ih =>
    let b := draw (capCoin D coin) (markSelect false) ω n
    let v := capCoin D coin (n, markSelect false n b) ω
    let k := origin false n b
    let S := accepted st len n
    let T := accepted st len (n+1)
    let k' := origin false (n+1) (Fin.snoc b v)
    have ho : k' = if v then if active false b then k else n else 0 := origin_snoc false b v
    change
      (active false (Fin.snoc b v) = true → k'∈T ∧ n+1≤k'+len k' ∧
        ∀ j ∈ T, j≠k' → j+len j<n+1) ∧
      (active false (Fin.snoc b v) = false → ∀ j ∈ T, j+len j<n+1)
    rw [active_snoc,ho]
    cases hact : active false b
    · have hp : ∀ j ∈ S, j+len j<n := ih.2 hact
      have hv : v=st n := by simp [v,markSelect,hact,capCoin,st]
      have he : T=if st n=true then insert n S else S := by
        change (if st n=true ∧ (∀ j ∈ S, j+len j<n) then insert n S else S) = _
        by_cases h : st n = true
        · rw [ite_eq_left ⟨h,hp⟩, ite_eq_left h]
        · rw [ite_eq_right (fun hh => h hh.1), ite_eq_right h]
      cases ht : st n
      · have hb : v=false := hv.trans ht
        have ht' : T=S := by rw [he,ht]; rfl
        rw [hb,ht']
        refine ⟨fun h => (Bool.false_ne_true h).elim,fun _ j hj => (hp j hj).trans (Nat.lt_succ_self _)⟩
      · have hb : v=true := hv.trans ht
        have ht' : T=insert n S := by rw [he,ht]; rfl
        have hif : (if v then if false then k else n else 0)=n := by rw [hb]; rfl
        rw [hif,hb,ht']
        refine ⟨fun _ => ⟨Finset.mem_insert_self _ _, ?_, ?_⟩,fun h => (Bool.false_ne_true h.symm).elim⟩
        · have hh := (visitLen_spec D hD coin ω n).1
          change 0<len n at hh
          omega
        · intro j hj hn
          exact (hp j ((Finset.mem_insert.mp hj).resolve_left hn)).trans (Nat.lt_succ_self _)
    · obtain ⟨hmem,hkn,hs⟩ := ih.1 hact
      have hki : k<n := (accepted_is_earlier_attempt st len k n hmem).1
      have hno : ¬ (∀ j∈S, j+len j<n) := fun h => (Nat.not_lt.mpr hkn) (h k hmem)
      have he : T=S := by simp [T,accepted,S,hno]
      have hv : v = true ↔ n < k+len k := by
        simpa [v,b,k,markSelect,hact,len] using capped_mark_at_active D hD coin ω k n hki hkn
      cases ht : v
      · have hkn' : k+len k ≤ n := by
          apply Nat.le_of_not_gt
          intro h
          have HH := hv.2 h
          rw [ht] at HH
          contradiction
        rw [he]
        refine ⟨fun h => (Bool.false_ne_true h).elim,fun _ j hj => ?_⟩
        by_cases h : j=k
        · simpa only [h] using hkn'.trans_lt (Nat.lt_succ_self _)
        · exact (hs j hj h).trans (Nat.lt_succ_self _)
      · rw [he]
        exact ⟨fun _ => ⟨hmem,Nat.succ_le_of_lt (hv.1 ht),
          fun j hj hn => (hs j hj hn).trans (Nat.lt_succ_self _)⟩,fun h => (Bool.false_ne_true h.symm).elim⟩

end RareRawPathLaw


namespace RareAttemptSeparation

theorem accepted_step {st : ℕ → Bool} {len : ℕ → ℕ} (n : ℕ) :
    accepted st len n ⊆ accepted st len (n+1) := by
  classical
  rw [accepted]
  split
  · exact Finset.subset_insert _ _
  · exact le_rfl

theorem accepted_le {st : ℕ → Bool} {len : ℕ → ℕ} {m n : ℕ} (h : m≤n) :
    accepted st len m ⊆ accepted st len n :=
  monotone_nat_of_le_succ (fun i => (accepted_step (st := st) (len := len) i)) h

theorem accepted_prefix_mem {st : ℕ → Bool} {len : ℕ → ℕ} {i m n : ℕ}
    (hi : i<m) (hm : m≤n) (hin : i ∈ accepted st len n) : i∈accepted st len m := by
  induction hm with
  | refl => exact hin
  | @step n hm ih =>
    classical
    apply ih
    rw [accepted] at hin
    split at hin
    next hs =>
      rcases Finset.mem_insert.mp hin with h | h
      · exact ((hi.trans_le hm).ne h).elim
      · exact h
    next => exact hin

end RareAttemptSeparation

namespace RareRawPathLaw
open RareAdaptiveAttempts RareAttemptSeparation

theorem draw_value_at_prefix {Ω K : Type*} (coin : ℕ × K → Ω → Bool)
    (sel : (n : ℕ) → (Fin n → Bool) → K) (ω : Ω) (n : ℕ) (i : Fin n) :
    draw coin sel ω n i = active false (draw coin sel ω (i.val+1)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (Fin.snoc (α := fun _ : Fin (n+1) => Bool) (draw coin sel ω n)
        (coin (n,sel n (draw coin sel ω n)) ω)) (Fin.last n) =
        active false (Fin.snoc (draw coin sel ω n) (coin (n,sel n (draw coin sel ω n)) ω))
      rw [Fin.snoc_last, active_snoc]
    · simpa only [draw,Fin.snoc_castSucc,Fin.val_castSucc] using ih j

noncomputable def scheduleFlags (len : ℕ → ℕ) (n : ℕ) (A : Finset ℕ) (i : Fin n) : Bool :=
  decide (∃ j∈A, j ≤ i.val ∧ i.val < j+len j)

/-- Exact overlap-safe scheduled renderer of the truncated marked-coin draw,
not merely a statement about attempted or accepted latent labels. -/
theorem capped_draw_eq_greedy_flags {Ω : Type*} (D : ℕ) (hD : 0<D)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (ω : Ω) (n : ℕ) :
    let st (j : ℕ) := coin (j,(false,0)) ω
    let len (j : ℕ) := visitLen D hD coin ω j
    draw (capCoin D coin) (markSelect false) ω n =
      scheduleFlags len n (accepted st len n) := by
  let st (j : ℕ) := coin (j,(false,0)) ω
  let len (j : ℕ) := visitLen D hD coin ω j
  change _ = scheduleFlags len n (accepted st len n)
  funext i
  rw [draw_value_at_prefix]
  let b := draw (capCoin D coin) (markSelect false) ω (i.val+1)
  let k := origin false (i.val+1) b
  change active false b = scheduleFlags len n (accepted st len n) i
  have H := capped_greedy_invariant D hD coin ω (i.val+1)
  change
    (active false b = true → k ∈ accepted st len (i.val+1) ∧
      i.val+1 ≤ k+len k ∧ ∀ j ∈ accepted st len (i.val+1), j≠k → j+len j < i.val+1) ∧
    (active false b = false → ∀ j ∈ accepted st len (i.val+1), j+len j < i.val+1) at H
  have hi : i.val+1≤n := Nat.succ_le_of_lt i.isLt
  cases hact : active false b
  · symm
    unfold scheduleFlags
    rw [decide_eq_false_iff_not]
    intro h
    obtain ⟨j,hj,hji,hend⟩ := h
    have hp := accepted_prefix_mem (Nat.lt_succ_of_le hji) hi hj
    have ht := H.2 hact j hp
    omega
  · symm
    unfold scheduleFlags
    rw [decide_eq_true_eq]
    obtain ⟨hk,hend,_⟩ := H.1 hact
    have hklt := (accepted_is_earlier_attempt st len k (i.val+1) hk).1
    exact ⟨k, accepted_le hi hk, Nat.le_of_lt_succ hklt, Nat.lt_of_succ_le hend⟩

end RareRawPathLaw
