module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators
namespace RareAttemptBudget

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Pairs within distance D that could interact across b belong to this
rectangle of sites. It intentionally overcounts and it clips at site zero. -/
def nearAcross (D b : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Ico (b-D) b ×ˢ Finset.Ico b (b+D)

theorem mem_nearAcross {D b i j : ℕ} (h₁ : i < b) (h₂ : b ≤ j) (hh : j-i ≤ D) :
    (i,j) ∈ nearAcross D b := by
  simp only [nearAcross, Finset.mem_product, Finset.mem_Ico]
  omega

private theorem nearAcross_card (D b : ℕ) : (nearAcross D b).card ≤ D*D := by
  rw [nearAcross, Finset.card_product, Nat.card_Ico, Nat.card_Ico]
  exact Nat.mul_le_mul (by omega) (by omega)

private theorem nearAcross_distinct {D b : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ nearAcross D b) : p.1 ≠ p.2 := by
  simp only [nearAcross, Finset.mem_product, Finset.mem_Ico] at hp
  omega

/-- Independent Bernoulli attempt collisions crossing any of the supplied
interior/strip boundaries. Length at most D makes this a rigorous overcount.
No event from this latent coupling is made available to the observer. -/
theorem cross_boundary_budget (μ : Measure Ω) [IsProbabilityMeasure μ]
    (start : ℕ → Ω → Bool) (hind : iIndepFun start μ)
    (a : ℝ≥0∞) (ha : ∀ i, μ (start i ⁻¹' {true}) = a)
    (cut : Finset ℕ) (D : ℕ) :
    μ {ω | ∃ b ∈ cut, ∃ i j : ℕ, i < b ∧ b ≤ j ∧ j-i ≤ D ∧
        start i ω = true ∧ start j ω = true} ≤
      (cut.card : ℝ≥0∞) * (D : ℝ≥0∞)^2 * a^2 := by
  let E (p : ℕ × ℕ) : Set Ω := (start p.1 ⁻¹' {true}) ∩ (start p.2 ⁻¹' {true})
  have hE (b : ℕ) (p : ℕ × ℕ) (hp : p ∈ nearAcross D b) : μ (E p) = a^2 := by
    have h := (hind.indepFun (nearAcross_distinct hp)).measure_inter_preimage_eq_mul
      {true} {true} (measurableSet_singleton true) (measurableSet_singleton true)
    simpa [E, pow_two, ha] using h
  have hrect (b : ℕ) : μ (⋃ p ∈ nearAcross D b, E p) ≤ (D:ℝ≥0∞)^2 * a^2 := by
    calc
      _ ≤ ∑ p ∈ nearAcross D b, μ (E p) := measure_biUnion_finset_le _ _
      _ = ((nearAcross D b).card:ℝ≥0∞) * a^2 := by
        rw [Finset.sum_congr rfl (fun p hp => hE b p hp)]
        simp
      _ ≤ _ := by
        simp only [pow_two, ← Nat.cast_mul]
        exact mul_le_mul' (by exact_mod_cast nearAcross_card D b) le_rfl
  calc
    _ ≤ μ (⋃ b ∈ cut, ⋃ p ∈ nearAcross D b, E p) := by
      refine measure_mono ?_
      rintro ω ⟨b,hb,i,j,hi,hj,hd,hai,haj⟩
      simp only [mem_iUnion]
      exact ⟨b,hb,(i,j),mem_nearAcross hi hj hd, by simpa [E] using And.intro hai haj⟩
    _ ≤ ∑ b ∈ cut, μ (⋃ p ∈ nearAcross D b, E p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _b ∈ cut, (D:ℝ≥0∞)^2*a^2 := Finset.sum_le_sum (fun b _ => hrect b)
    _ = _ := by simp [mul_assoc]

/-- Suppression of attempted starts on a short terminal strip or residual block. -/
theorem suppress_attempts_budget (μ : Measure Ω)
    (start : ℕ → Ω → Bool) (a : ℝ≥0∞)
    (ha : ∀ i, μ (start i ⁻¹' {true}) = a) (I : Finset ℕ) :
    μ {ω | ∃ i ∈ I, start i ω = true} ≤ (I.card : ℝ≥0∞)*a := by
  have he : {ω | ∃ i ∈ I, start i ω = true} =
      ⋃ i ∈ I, start i ⁻¹' ({true}:Set Bool) := by ext; simp
  rw [he]
  simpa [ha] using (measure_biUnion_finset_le (μ := μ) I (fun i => start i ⁻¹' {true}))

/-- Independent Bernoulli attempts and continuation marks, with literal tail
q^D. Length marks count continuation successes; each length is 1 plus its mark. -/
theorem cap_length_budget (μ : Measure Ω) [IsProbabilityMeasure μ]
    (start : ℕ → Ω → Bool) (lengthMark : ℕ → Ω → ℕ)
    (hind : ∀ i, IndepFun (start i) (lengthMark i) μ)
    (a q : ℝ≥0∞) (ha : ∀ i, μ (start i ⁻¹' {true}) = a)
    (D : ℕ) (hq : ∀ i, μ (lengthMark i ⁻¹' Ici D) = q^D) (I : Finset ℕ) :
    μ {ω | ∃ i ∈ I, start i ω = true ∧ D < lengthMark i ω + 1} ≤
      (I.card : ℝ≥0∞)*a*q^D := by
  have he : {ω | ∃ i ∈ I, start i ω = true ∧ D < lengthMark i ω + 1} =
      ⋃ i ∈ I, (start i ⁻¹' ({true}:Set Bool)) ∩ (lengthMark i ⁻¹' Ici D) := by
    ext ω
    simp [and_left_comm]
  rw [he]
  have hh (i : ℕ) : μ (start i ⁻¹' ({true}:Set Bool) ∩ (lengthMark i ⁻¹' Ici D)) = a*q^D := by
    rw [(hind i).measure_inter_preimage_eq_mul {true} (Ici D) (measurableSet_singleton _) measurableSet_Ici,
      ha,hq]
  simpa [hh,mul_assoc] using (measure_biUnion_finset_le (μ := μ) I
    (fun i => start i ⁻¹' ({true}:Set Bool) ∩ (lengthMark i ⁻¹' Ici D)))

/-- Literal uncapped geometric continuation event, constructed from the next
D independent coins. It is the event length > D, without any truncation law
being assumed. -/
theorem continuation_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (coin : ℕ → Ω → Bool) (hind : iIndepFun coin μ)
    (q : ℝ≥0∞) (hq : ∀ i, μ (coin i ⁻¹' {true}) = q) (D : ℕ) :
    μ {ω | ∀ j < D, coin j ω = true} = q^D := by
  have he : {ω | ∀ j < D, coin j ω = true} =
      ⋂ j ∈ Finset.range D, coin j ⁻¹' ({true}:Set Bool) := by ext; simp
  rw [he, hind.measure_inter_preimage_eq_mul (Finset.range D)
    (fun _ _ => measurableSet_singleton true)]
  simp [hq]

/-- Cap the actual positive geometric lengths generated by continuation coins.
The loss is charged only when a start is *attempted* and the first D coins
continue, so any deterministic acceptance rule has no larger cap loss. -/
theorem cap_actual_continuation_budget (μ : Measure Ω) [IsProbabilityMeasure μ]
    (start : ℕ → Ω → Bool) (coin : ℕ → ℕ → Ω → Bool)
    (hind : ∀ i, iIndepFun (coin i) μ)
    (hstart : ∀ i, IndepFun (start i) (fun ω j => coin i j ω) μ)
    (a q : ℝ≥0∞) (ha : ∀ i, μ (start i ⁻¹' {true}) = a)
    (hq : ∀ i j, μ (coin i j ⁻¹' {true}) = q) (D : ℕ) (I : Finset ℕ) :
    μ {ω | ∃ i ∈ I, start i ω = true ∧ ∀ j < D, coin i j ω = true} ≤
      (I.card : ℝ≥0∞)*a*q^D := by
  let L : Set (ℕ → Bool) := ⋂ j ∈ Finset.range D, (fun f : ℕ → Bool => f j) ⁻¹' {true}
  have hL : MeasurableSet L := by
    unfold L
    exact MeasurableSet.biInter (Finset.countable_toSet (Finset.range D)) (fun j _ =>
      (measurable_pi_apply j) (measurableSet_singleton true))
  let E (i : ℕ) := (start i ⁻¹' {true}) ∩ ((fun ω j => coin i j ω) ⁻¹' L)
  have hpre (i : ℕ) : (fun ω j => coin i j ω) ⁻¹' L =
      {ω | ∀ j < D, coin i j ω = true} := by ext; simp [L]
  have hE (i : ℕ) : μ (E i) = a*q^D := by
    change μ ((start i ⁻¹' {true}) ∩ ((fun ω j => coin i j ω) ⁻¹' L)) = _
    rw [(hstart i).measure_inter_preimage_eq_mul {true} L (measurableSet_singleton true) hL,
      ha, hpre, continuation_tail μ (coin i) (hind i) q (hq i) D]
  have he : {ω | ∃ i ∈ I, start i ω = true ∧ ∀ j < D, coin i j ω = true} =
      ⋃ i ∈ I, E i := by
    ext ω
    simp only [E, hpre, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨i,hi,hs,hc⟩
      exact ⟨i,hi,hs,hc⟩
    · rintro ⟨i,hi,hs,hc⟩
      exact ⟨i,hi,hs,hc⟩
  rw [he]
  simpa [hE,mul_assoc] using (measure_biUnion_finset_le (μ := μ) I E)

/-- Pass a latent exceptional-event budget to observation-only full event
discrepancy, without conditioning the observer on any hidden labels. -/
theorem observed_event_coupling {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X Y' : Ω → Y)
    (mX : Measurable X) (mY : Measurable Y') (bad : Set Ω)
    (hag : ∀ ω ∉ bad, X ω = Y' ω) (S : Set Y) (mS : MeasurableSet S) :
    |(μ.map X).real S-(μ.map Y').real S| ≤ μ.real bad := by
  have hXY : X ⁻¹' S ⊆ Y' ⁻¹' S ∪ bad := by
    intro ω hω
    by_cases h : ω ∈ bad
    · exact Or.inr h
    · exact Or.inl (by simpa [← hag ω h] using hω)
  have hYX : Y' ⁻¹' S ⊆ X ⁻¹' S ∪ bad := by
    intro ω hω
    by_cases h : ω ∈ bad
    · exact Or.inr h
    · exact Or.inl (by simpa [hag ω h] using hω)
  have h₁ := (measure_mono (μ := μ) hXY).trans (measure_union_le (μ := μ) (Y' ⁻¹' S) bad)
  have h₂ := (measure_mono (μ := μ) hYX).trans (measure_union_le (μ := μ) (X ⁻¹' S) bad)
  have h₁' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h₁
  have h₂' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h₂
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h₁' h₂'
  simp only [Measure.real, Measure.map_apply mX mS, Measure.map_apply mY mS]
  rw [abs_le]
  constructor <;> linarith

end RareAttemptBudget


namespace RareAttemptSeparation

/-- A start at i is allowed only after all earlier accepted intervals and
their forced one-frame background gaps. -/
noncomputable def accepted (start : ℕ → Bool) (len : ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => by
      classical
      exact if start n = true ∧ ∀ j ∈ accepted start len n, j+len j < n
        then insert n (accepted start len n) else accepted start len n

/-- Same chronological scan, but blocking is performed independently within
each group. Its output is the union of the independent group schedules. -/
noncomputable def grouped {G : Type*} (start : ℕ → Bool) (len : ℕ → ℕ)
    (grp : ℕ → G) : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => by
      classical
      exact if start n = true ∧ ∀ j ∈ grouped start len grp n, grp j = grp n → j+len j < n
        then insert n (grouped start len grp n) else grouped start len grp n

theorem accepted_is_earlier_attempt (start : ℕ → Bool) (len : ℕ → ℕ) (i n : ℕ)
    (hi : i ∈ accepted start len n) : i<n ∧ start i = true := by
  induction n with
  | zero => simp [accepted] at hi
  | succ n ih =>
    classical
    rw [accepted] at hi
    split at hi
    next h =>
      rw [Finset.mem_insert] at hi
      obtain rfl | hi := hi
      · exact ⟨Nat.lt_succ_self _, h.1⟩
      · exact ⟨(ih hi).1.trans (Nat.lt_succ_self _), (ih hi).2⟩
    next h =>
      exact ⟨(ih hi).1.trans (Nat.lt_succ_self _), (ih hi).2⟩

/-- Deterministic coupling step from the actual attempted-start rule:
on the complement of the cross-group attempted collision event, processing
groups independently changes no accepted start. Lengths may be capped, not
conditioned on, and groups need not have any special shape. -/
theorem group_split_no_change {G : Type*} (start : ℕ → Bool) (len : ℕ → ℕ)
    (grp : ℕ → G) (D : ℕ) (hlen : ∀ i, len i ≤ D) (n : ℕ)
    (hsep : ∀ i j, i<j → j<n → start i=true → start j=true → grp i ≠ grp j → D < j-i) :
    grouped start len grp n = accepted start len n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    classical
    have ho := ih (fun i j e hj => hsep i j e (hj.trans (Nat.lt_succ_self _)))
    rw [grouped, accepted, ho]
    congr 1
    apply propext
    constructor
    · rintro ⟨hs,hcheck⟩
      refine ⟨hs,?_⟩
      intro i hi
      by_cases h : grp i = grp n
      · exact hcheck i hi h
      · have hA := accepted_is_earlier_attempt start len i n hi
        have hD := hsep i n hA.1 (Nat.lt_succ_self _) hA.2 hs h
        have hL := hlen i
        omega
    · exact fun ⟨hs,hcheck⟩ => ⟨hs,fun i hi _ => hcheck i hi⟩

/-- If adjacent label changes occur only at cuts, every two differently
labelled sites have a cut separating them. -/
theorem exists_cut_between {G : Type*} (grp : ℕ → G) (cut : Finset ℕ)
    (hcut : ∀ k, grp k ≠ grp (k+1) → k+1 ∈ cut)
    {i j : ℕ} (hij : i<j) (hgrp : grp i ≠ grp j) :
    ∃ b ∈ cut, i<b ∧ b≤j := by
  classical
  by_contra! h
  apply hgrp
  have step (k : ℕ) (hik : i ≤ k) (hkj : k<j) : grp k = grp (k+1) := by
    by_contra he
    have ht := h (k+1) (hcut k he) (by omega)
    omega
  have h' (k : ℕ) (hk : i ≤ k) (hkj : k ≤ j) : grp i = grp k := by
    induction k with
    | zero =>
      have e : i=0 := by omega
      rw [e]
    | succ k ih =>
      by_cases he : i=k+1
      · rw [he]
      · exact (ih (by omega) (by omega)).trans (step k (by omega) (by omega))
  exact h' j (by omega) le_rfl

end RareAttemptSeparation


open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RareAttemptSeparation

/-- The conditional discrepancy bound is for raw rendered observations, not
for an experiment with accepted/attempted labels revealed. The same render
function uses the common emission canvas for either start schedule. -/
theorem split_raw_event_discrepancy {Ω Obs G : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Obs]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (start : ℕ → Ω → Bool) (len : ℕ → Ω → ℕ)
    (grp : ℕ → G) (D n : ℕ) (hlen : ∀ i ω, len i ω ≤ D)
    (hind : iIndepFun start μ) (a : ℝ≥0∞) (ha : ∀ i, μ (start i ⁻¹' {true}) = a)
    (cut : Finset ℕ) (hcut : ∀ k, grp k ≠ grp (k+1) → k+1 ∈ cut)
    (render : Ω → Finset ℕ → Obs)
    (mX : Measurable (fun ω => render ω (accepted (fun i => start i ω) (fun i => len i ω) n)))
    (mY : Measurable (fun ω => render ω (grouped (fun i => start i ω) (fun i => len i ω) grp n)))
    (S : Set Obs) (mS : MeasurableSet S) :
    |(μ.map (fun ω => render ω (accepted (fun i => start i ω) (fun i => len i ω) n))).real S -
      (μ.map (fun ω => render ω (grouped (fun i => start i ω) (fun i => len i ω) grp n))).real S|
    ≤ ((cut.card : ℝ≥0∞) * (D : ℝ≥0∞)^2 * a^2).toReal := by
  let bad := {ω | ∃ b ∈ cut, ∃ i j : ℕ, i < b ∧ b ≤ j ∧ j-i ≤ D ∧
        start i ω = true ∧ start j ω = true}
  have ha' : a ≤ 1 := by rw [← ha 0]; exact prob_le_one
  have hafin : a ≠ ∞ := ne_top_of_le_ne_top (by simp) ha'
  have hfit : (cut.card : ℝ≥0∞) * (D : ℝ≥0∞)^2 * a^2 ≠ ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp))
      (by
        rw [pow_two]
        exact ENNReal.mul_ne_top hafin hafin)
  have hbad : μ.real bad ≤ ((cut.card : ℝ≥0∞) * (D : ℝ≥0∞)^2 * a^2).toReal :=
    ENNReal.toReal_mono hfit (RareAttemptBudget.cross_boundary_budget μ start hind a ha cut D)
  refine (RareAttemptBudget.observed_event_coupling μ _ _ mX mY bad ?_ S mS).trans hbad
  intro ω hω
  congr 1
  symm
  refine group_split_no_change (fun i => start i ω) (fun i => len i ω) grp D (fun i => hlen i ω) n ?_
  intro i j hij _ hi hj hg
  by_contra! hjD
  obtain ⟨b,hb,hbi,hbj⟩ := exists_cut_between grp cut hcut hij hg
  exact hω ⟨b,hb,i,j,hbi,hbj,hjD,hi,hj⟩
end RareAttemptSeparation
