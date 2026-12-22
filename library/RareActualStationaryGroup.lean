module

public import RareCappedGreedy

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace RareRawPathLaw
variable {Ω : Type*} [MeasurableSpace Ω]

theorem visitLen_measurable (D : ℕ) (hD : 0<D)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (mcoin : ∀ k, Measurable (coin k)) (k : ℕ) :
    Measurable (fun ω => visitLen D hD coin ω k) := by
  refine measurable_to_countable' (fun l => ?_)
  let C : Set Ω := {ω | l=D ∨ coin (k+l,(true,k)) ω=false}
  let P : Set Ω := ⋂ j ∈ Finset.Ico 1 l, coin (k+j,(true,k)) ⁻¹' {true}
  have mP : MeasurableSet P := by
    unfold P
    exact MeasurableSet.biInter (Finset.countable_toSet (Finset.Ico 1 l)) (fun j _ =>
      (mcoin (k+j,(true,k))) (measurableSet_singleton true))
  have mC : MeasurableSet C := by
    by_cases h : l=D
    · have he : C=univ := by ext ω; simp [C,h]
      rw [he]
      exact MeasurableSet.univ
    · exact (mcoin (k+l,(true,k))) (measurableSet_singleton false) |>.congr
        (by ext ω; simp [C,h])
  by_cases hl : 0<l ∧ l≤D
  · have hE : (fun ω => visitLen D hD coin ω k) ⁻¹' ({l} : Set ℕ) = C ∩ P := by
      ext ω
      change visitLen D hD coin ω k = l ↔ ω ∈ C ∧ ω ∈ P
      let L := visitLen D hD coin ω k
      obtain ⟨hL,hld,hc,hpre⟩ := visitLen_spec D hD coin ω k
      change 0<L at hL
      change L≤D at hld
      change L=D ∨ coin (k+L,(true,k)) ω=false at hc
      change (∀ j, 0<j → j<L → coin (k+j,(true,k)) ω=true) at hpre
      change L=l ↔ (l=D ∨ _) ∧ ω ∈ P
      simp only [P, mem_iInter, Finset.mem_Ico, mem_preimage, mem_singleton_iff]
      constructor
      · intro he
        rw [← he]
        exact ⟨hc,fun j hj => hpre j (by omega) hj.2⟩
      · rintro ⟨hd,hg⟩
        have hLl : L≤l := by
          exact Nat.find_min' _ ⟨hl.1,hd⟩
        refine le_antisymm hLl (le_of_not_gt ?_)
        intro hlt
        have hg' := hg L ⟨by omega,hlt⟩
        rcases hc with he | he
        · omega
        · rw [hg'] at he
          contradiction
    rw [hE]
    exact mC.inter mP
  · have hE : (fun ω => visitLen D hD coin ω k) ⁻¹' ({l} : Set ℕ) = ∅ := by
      ext ω
      change visitLen D hD coin ω k = l ↔ False
      refine ⟨fun he => ?_,False.elim⟩
      have hh := visitLen_spec D hD coin ω k
      dsimp only at hh
      rw [he] at hh
      exact hl ⟨hh.1,hh.2.1⟩
    rw [hE]
    exact MeasurableSet.empty

end RareRawPathLaw

namespace RareAttemptSeparation
variable {Ω G : Type*} [MeasurableSpace Ω]

theorem grouped_measurable (st : ℕ → Ω → Bool) (len : ℕ → Ω → ℕ) (grp : ℕ → G)
    (ms : ∀ i, Measurable (st i)) (ml : ∀ i, Measurable (len i)) (n : ℕ) :
    Measurable (fun ω => grouped (fun i => st i ω) (fun i => len i ω) grp n) := by
  classical
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let F (ω : Ω) := grouped (fun i => st i ω) (fun i => len i ω) grp n
    have mF : Measurable F := ih
    let R (j : ℕ) : Set Ω := {ω | j ∈ F ω → grp j=grp n → j+len j ω<n}
    have mR (j : ℕ) : MeasurableSet (R j) := by
      by_cases hgrp : grp j=grp n
      · have hE : R j = (F ⁻¹' {s | j ∈ s})ᶜ ∪ {ω | j+len j ω<n} := by
          ext ω
          simp [R,hgrp,imp_iff_not_or]
        rw [hE]
        exact ((mF (Set.to_countable _).measurableSet).compl).union
          (measurableSet_lt (measurable_const.add (ml j)) measurable_const)
      · have he : R j=univ := by ext; simp [R,hgrp]
        rw [he]
        exact MeasurableSet.univ
    have mG : MeasurableSet {ω | st n ω=true ∧ ∀ j∈F ω, grp j=grp n → j+len j ω<n} := by
      have he : {ω | st n ω=true ∧ ∀ j∈F ω, grp j=grp n → j+len j ω<n} =
          (st n ⁻¹' {true}) ∩ (⋂ j, R j) := by
        ext ω
        simp [R]
      rw [he]
      exact ((ms n) (measurableSet_singleton true)).inter (MeasurableSet.iInter mR)
    change Measurable (fun ω => if st n ω=true ∧ ∀ j∈F ω, grp j=grp n → j+len j ω<n
      then insert n (F ω) else F ω)
    exact Measurable.ite mG ((measurable_of_countable (insert n)).comp mF) mF

end RareAttemptSeparation


namespace RareRawPathLaw
open RareRawRN RareAdaptiveAttempts RareAttemptBudget RareAttemptSeparation
variable {Ω Y G : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- Exact grouped capped renderer on the common hidden marks and raw tape.
A site's output is rare precisely when a group-accepted marked interval covers
it. On the no-cross-collision event ordering the overwrites is immaterial. -/
noncomputable def groupedRaw (D : ℕ) (hD : 0<D)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (grp : ℕ → G) (n : ℕ)
    (z : Ω × Word (Y×Y) n) : Word Y n :=
  let st (i : ℕ) := coin (i,(false,0)) z.1
  let len (i : ℕ) := visitLen D hD coin z.1 i
  render n (scheduleFlags len n (grouped st len grp n)) z.2

private theorem grouped_mem_lt (st : ℕ → Bool) (len : ℕ → ℕ) (grp : ℕ → G)
    (n i : ℕ) (hi : i ∈ grouped st len grp n) : i < n := by
  classical
  induction n with
  | zero => simp [grouped] at hi
  | succ n ih =>
    rw [grouped] at hi
    split at hi
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Nat.lt_succ_self _
      · exact (ih hi).trans (Nat.lt_succ_self _)
    · exact (ih hi).trans (Nat.lt_succ_self _)

theorem groupedRaw_measurable (D : ℕ) (hD : 0<D)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool)
    (mcoin : ∀ k, Measurable (coin k)) (grp : ℕ → G) (n : ℕ) :
    Measurable (groupedRaw (Y := Y) D hD coin grp n) := by
  let st (i : ℕ) := coin (i,(false,0))
  let len (i : ℕ) (ω : Ω) := visitLen D hD coin ω i
  let U (ω : Ω) := grouped (fun i => st i ω) (fun i => len i ω) grp n
  have ml (i : ℕ) : Measurable (len i) := visitLen_measurable D hD coin mcoin i
  have mU : Measurable U := grouped_measurable st len grp (fun _ => mcoin _) ml n
  let data (ω : Ω) : (Fin n → ℕ) × Finset ℕ := (fun i => len i ω, U ω)
  have mD : Measurable data := (Measurable.of_eval (fun i : Fin n => ml i)).prodMk mU
  let read (d : (Fin n→ℕ) × Finset ℕ) : Fin n → Bool :=
    scheduleFlags (fun i => if h : i<n then d.1 ⟨i,h⟩ else 0) n (d.2.filter (·<n))
  have hU (ω : Ω) : U ω ⊆ Finset.range n := fun i hi =>
    Finset.mem_range.mpr (grouped_mem_lt (fun i => st i ω) (fun i => len i ω) grp n i hi)
  have her (ω : Ω) : read (data ω) = scheduleFlags (fun j => len j ω) n (U ω) := by
    classical
    funext i
    have hfilter : (U ω).filter (·<n) = U ω := Finset.filter_eq_self.mpr (fun j hj => Finset.mem_range.mp (hU ω hj))
    change scheduleFlags (fun j => if h : j<n then len j ω else 0) n
      ((U ω).filter (·<n)) i = scheduleFlags (fun j => len j ω) n (U ω) i
    rw [hfilter]
    unfold scheduleFlags
    simp only [decide_eq_decide]
    constructor
    · rintro ⟨j,hj,hji,hrest⟩
      exact ⟨j,hj,hji,by simpa only [dite_eq_left (Finset.mem_range.mp (hU ω hj))] using hrest⟩
    · rintro ⟨j,hj,hji,hrest⟩
      refine ⟨j,hj,hji,?_⟩
      simpa only [dite_eq_left (Finset.mem_range.mp (hU ω hj))] using hrest
  let R : (Fin n→Bool) × Word (Y×Y) n → Word Y n := fun z => render n z.1 z.2
  have mR : Measurable R := measurable_from_prod_countable_right (fun b => render_measurable n b)
  have mr : Measurable read := measurable_of_countable _
  have hF : groupedRaw (Y := Y) D hD coin grp n =
      R ∘ Prod.map (read ∘ data) (id : Word (Y×Y) n → Word (Y×Y) n) := by
    funext z
    change render n (scheduleFlags (fun j => len j z.1) n (U z.1)) z.2 =
      render n (read (data z.1)) z.2
    rw [her]
  rw [hF]
  exact mR.comp ((mr.comp mD).prodMap measurable_id)

theorem actual_cap_vs_group (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a : ℝ} (ha : 0 ≤ a)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (mcoin : ∀ k, Measurable (coin k))
    (hi : iIndepFun coin ρ) (hm : ∀ k, ρ (coin (k,(false,0)) ⁻¹' {true}) = ENNReal.ofReal a)
    (D n : ℕ) (hD : 0 < D) (grp : ℕ → G) (cuts : Finset ℕ)
    (hcut : ∀ i, grp i ≠ grp (i+1) → i+1∈cuts) (S : Set (Word Y n)) (mS : MeasurableSet S) :
    |(((ρ.prod (nullWord (μ.prod ν) n)).map (fun z =>
        render n (draw (capCoin D coin) (markSelect false) z.1 n) z.2))).real S -
      ((ρ.prod (nullWord (μ.prod ν) n)).map (groupedRaw D hD coin grp n)).real S|
      ≤ (cuts.card:ℝ)*(D:ℝ)^2*a^2 := by
  let W := nullWord (μ.prod ν) n
  let _ : IsProbabilityMeasure W := null_probability (μ.prod ν) n
  let X : Ω × Word (Y×Y) n → Word Y n := fun z =>
    render n (draw (capCoin D coin) (markSelect false) z.1 n) z.2
  let st (i : ℕ) := coin (i,(false,0))
  let bad : Set Ω := {ω | ∃ b∈cuts, ∃ i j : ℕ, i<b ∧ b≤j ∧ j-i≤D ∧ st i ω=true ∧ st j ω=true}
  have hst : iIndepFun st ρ := hi.precomp (fun i j he => congrArg Prod.fst he)
  have hB := cross_boundary_budget ρ st hst (ENNReal.ofReal a) hm cuts D
  have mc (k : ℕ×(Bool×ℕ)) : Measurable (capCoin D coin k) := by
    unfold capCoin
    split
    · exact measurable_const
    · exact mcoin k
  let R : (Fin n→Bool) × Word (Y×Y) n → Word Y n := fun z => render n z.1 z.2
  have mR : Measurable R := measurable_from_prod_countable_right (fun b => render_measurable n b)
  have mX : Measurable X :=
    mR.comp (((measurable_draw (capCoin D coin) mc (markSelect false) n).comp measurable_fst).prodMk measurable_snd)
  have mG := groupedRaw_measurable (Y := Y) D hD coin mcoin grp n
  have H := observed_event_coupling (ρ.prod W) X (groupedRaw D hD coin grp n) mX mG (Prod.fst ⁻¹' bad) ?_ S mS
  · have hproj : (ρ.prod W).real (Prod.fst ⁻¹' bad) = (ρ bad).toReal := by
      rw [Measure.real, show Prod.fst ⁻¹' bad = bad ×ˢ (univ : Set (Word (Y×Y) n)) by ext; simp,
        Measure.prod_prod, measure_univ, mul_one]
    rw [hproj] at H
    have hDfin : (D : ℝ≥0∞)^2 ≠ ∞ := by
      rw [pow_two]
      exact ENNReal.mul_ne_top (by simp) (by simp)
    have hafin : (ENNReal.ofReal a)^2 ≠ ∞ := by
      rw [pow_two]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hb' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hDfin) hafin) hB
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal ha] at hb'
    exact H.trans hb'
  · intro z hz
    unfold X groupedRaw
    rw [capped_draw_eq_greedy_flags D hD coin z.1 n]
    dsimp only
    rw [group_split_no_change (fun i => st i z.1) (fun i => visitLen D hD coin z.1 i) grp D
      (fun i => (visitLen_spec D hD coin z.1 i).2.1) n]
    intro i j hij _ hi' hj hg
    by_contra! hjD
    obtain ⟨b,hb,hbi,hbj⟩ := exists_cut_between grp cuts hcut hij hg
    exact hz ⟨b,hb,i,j,hbi,hbj,hjD,hi',hj⟩

/-- Lemma 4's complete initial omitted-event comparison, at the literal
grouped observable law, before suppressing arbitrary strip starts or making
any analytic Hellinger approximation. -/
theorem actual_stationary_to_group (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a q : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (mcoin : ∀ k, Measurable (coin k))
    (hi : iIndepFun coin ρ)
    (hm : ∀ k b, ρ (coin k ⁻¹' {b}) = transition a q k.2.1 b)
    (D n : ℕ) (hD : 0 < D) (grp : ℕ → G) (cuts : Finset ℕ)
    (hcut : ∀ i, grp i ≠ grp (i+1) → i+1∈cuts) (S : Set (Word Y n)) (mS : MeasurableSet S) :
    |(observedWord (transition a q) μ ν (stationary a q) n).real S -
      ((ρ.prod (nullWord (μ.prod ν) n)).map (groupedRaw D hD coin grp n)).real S|
      ≤ a/(1-q+a) + (n:ℝ)*a*q^D + (cuts.card:ℝ)*(D:ℝ)^2*a^2 := by
  have H0 := start_background_cost μ ν ha ha1 hq hq1 n S
  have H1 := geometric_raw_cap_cost ρ μ ν ha hq coin mcoin hi hm D n hD S mS
  have H2 := actual_cap_vs_group ρ μ ν ha coin mcoin hi (fun k => hm (k,(false,0)) true)
    D n hD grp cuts hcut S mS
  let P0 := (observedWord (transition a q) μ ν (stationary a q) n).real S
  let P1 := (rawWord (transition a q) μ ν n false).real S
  let P2 := (((ρ.prod (nullWord (μ.prod ν) n)).map (fun z =>
    render n (draw (capCoin D coin) (markSelect false) z.1 n) z.2))).real S
  let P3 := ((ρ.prod (nullWord (μ.prod ν) n)).map (groupedRaw D hD coin grp n)).real S
  change |P0-P3| ≤ _
  calc
    |P0-P3| = |(P0-P1)+(P1-P2)+(P2-P3)| := by congr 1; ring
    _ ≤ |P0-P1|+|P1-P2|+|P2-P3| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add H0 H1) H2

end RareRawPathLaw
