module

public import RareActualSuppressedGroup
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open RareAttemptSeparation MeasureTheory ProbabilityTheory
namespace RareGroupedIndependence
theorem group_restrict {G : Type*} [DecidableEq G] (st : ℕ → Bool) (len : ℕ → ℕ)
    (grp : ℕ → G) (g : G) (n : ℕ) :
    (grouped st len grp n).filter (fun i => grp i = g) =
      accepted (fun i => if grp i = g then st i else false) len n := by
  classical
  induction n with
  | zero => simp [grouped,accepted]
  | succ n ih =>
    by_cases hn : grp n = g
    · have hc : (st n = true ∧ ∀ j ∈ grouped st len grp n, grp j = grp n → j+len j < n) ↔
          (st n = true ∧ ∀ j ∈ accepted (fun i => if grp i = g then st i else false) len n,
            j+len j < n) := by
        rw [← ih, hn]
        simp only [Finset.mem_filter, and_imp]
      rw [grouped,accepted]
      simp only [ite_eq_left hn]
      split
      next h => simp only [ite_eq_left (hc.mp h), Finset.filter_insert, ite_eq_left hn, ih]
      next h => simp only [ite_eq_right (fun e => h (hc.mpr e)), ih]
    · rw [grouped,accepted]
      simp only [ite_eq_right hn, Bool.false_eq_true, false_and, ite_false]
      split
      next h => simpa only [Finset.filter_insert, ite_eq_right hn] using ih
      next h => exact ih

theorem accepted_congr (st st' : ℕ → Bool) (len len' : ℕ → ℕ) (n : ℕ)
    (hs : ∀ i < n, st i = st' i)
    (hl : ∀ i < n, st i = true → len i = len' i) :
    accepted st len n = accepted st' len' n := by
  classical
  induction n with
  | zero => simp [accepted]
  | succ n ih =>
    have hrec := ih (fun i hi => hs i (by omega)) (fun i hi => hl i (by omega))
    have hlen (j : ℕ) (hj : j ∈ accepted st len n) : len j = len' j := by
      have h := accepted_is_earlier_attempt st len j n hj
      exact hl j (by omega) h.2
    rw [accepted,accepted,← hrec,← hs n (by omega)]
    have hh : (∀ j ∈ accepted st len n, j+len j < n) ↔
       ∀ j ∈ accepted st len n, j+len' j < n := by
      constructor <;> intro h j hj <;> simpa only [hlen j hj] using h j hj
    simp only [hh]

end RareGroupedIndependence

namespace RareGroupedIndependence
open RareRawPathLaw

theorem flag_eq_local {G : Type*} [DecidableEq G] (sup : Finset ℕ)
    (st : ℕ → Bool) (len : ℕ → ℕ) (grp : ℕ → G) (n : ℕ)
    (hstop : ∀ j ∈ sup, st j = false)
    (hfit : ∀ j i, j ∉ sup → j ≤ i → i < j+len j → i<n → grp j = grp i)
    (i : Fin n) :
    scheduleFlags len n (grouped st len grp n) i =
      scheduleFlags len n (accepted (fun j => if grp j = grp i then st j else false) len n) i := by
  classical
  rw [← group_restrict st len grp (grp i) n]
  unfold scheduleFlags
  congr 1
  apply propext
  constructor
  · rintro ⟨j,hj,hji,hil⟩
    refine ⟨j,Finset.mem_filter.mpr ⟨hj,?_⟩,hji,hil⟩
    apply hfit j i _ hji hil i.isLt
    intro hs
    have htrue : st j = true := by
      have hmem (k : ℕ) (h : j ∈ grouped st len grp k) : st j = true := by
        induction k with
        | zero => simp [grouped] at h
        | succ k ih =>
          rw [grouped] at h
          split at h
          next hh =>
            rcases Finset.mem_insert.mp h with e|ho
            · subst j; exact hh.1
            · exact ih ho
          next => exact ih h
      exact hmem n hj
    rw [hstop j hs] at htrue
    contradiction
  · rintro ⟨j,hj,hji,hil⟩
    exact ⟨j,(Finset.mem_filter.mp hj).1,hji,hil⟩

theorem flag_of_local_congr {G : Type*} [DecidableEq G] (st st' : ℕ → Bool)
    (len len' : ℕ → ℕ) (grp : ℕ → G) (n : ℕ) (i : Fin n)
    (hs : ∀ j < n, grp j = grp i → st j = st' j)
    (hl : ∀ j < n, grp j = grp i → st j = true → len j = len' j) :
    scheduleFlags len n (accepted (fun j => if grp j = grp i then st j else false) len n) i =
      scheduleFlags len' n (accepted (fun j => if grp j = grp i then st' j else false) len' n) i := by
  classical
  let r (j : ℕ) := if grp j = grp i then st j else false
  let r' (j : ℕ) := if grp j = grp i then st' j else false
  have hc (j : ℕ) (hj : j<n) (ht : r j=true) : len j = len' j := by
    by_cases hg : grp j = grp i
    · exact hl j hj hg (by simpa only [r, ite_eq_left hg] using ht)
    · simp [r,hg] at ht
  change scheduleFlags len n (accepted r len n) i =
    scheduleFlags len' n (accepted r' len' n) i
  have hA := accepted_congr r r' len len' n (fun j hj => by
    by_cases hg : grp j = grp i
    · simp [r,r',hg,hs j hj hg]
    · simp [r,r',hg]) hc
  rw [← hA]
  have hm (j : ℕ) (hj : j ∈ accepted r len n) : len j = len' j :=
    hc j (accepted_is_earlier_attempt r len j n hj).1 (accepted_is_earlier_attempt r len j n hj).2
  unfold scheduleFlags
  congr 1
  apply propext
  constructor <;> rintro ⟨j,hj,hji,hil⟩
  · exact ⟨j,hj,hji,by simpa only [hm j hj] using hil⟩
  · exact ⟨j,hj,hji,by simpa only [hm j hj]⟩

end RareGroupedIndependence

namespace RareGroupedIndependence
open RareRawPathLaw

abbrev Source (Y : Type*) (n : ℕ) :=
  (ℕ → Bool) × ((ℕ → ℕ) × (Fin n → Y×Y))

noncomputable def localObs {G Y : Type*} [DecidableEq G] (n : ℕ)
    (grp : ℕ → G) (g : G) (z : Source Y n)
    (i : {i : Fin n // grp i = g}) : Y :=
  let A := accepted (fun j => if grp j = g then z.1 j else false) z.2.1 n
  _root_.cond (scheduleFlags z.2.1 n A i.1) (z.2.2 i.1).2 (z.2.2 i.1).1

theorem localObs_measurable {G Y : Type*} [DecidableEq G] [MeasurableSpace Y] (n : ℕ)
    (grp : ℕ → G) (g : G) :
    Measurable (localObs (Y:=Y) n grp g) := by
  classical
  let st (j : ℕ) (z : Source Y n) := if grp j = g then z.1 j else false
  let len (j : ℕ) (z : Source Y n) := z.2.1 j
  have ms (j : ℕ) : Measurable (st j) := by
    by_cases h : grp j = g
    · have hm : Measurable (fun z : Source Y n => z.1 j) :=
        (measurable_pi_apply j).comp measurable_fst
      simpa only [st,ite_eq_left h] using hm
    · simpa only [st,ite_eq_right h] using
        (measurable_const : Measurable (fun _ : Source Y n => false))
  have ml (j : ℕ) : Measurable (len j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  let A (z : Source Y n) := accepted (fun j => st j z) (fun j => len j z) n
  have mA : Measurable A := by
    have hm := grouped_measurable (Ω:=Source Y n) st len (fun _ => ()) ms ml n
    convert hm using 1
    funext z
    have h := group_restrict (fun j => st j z) (fun j => len j z) (fun _ => ()) () n
    simpa [A] using h.symm
  apply Measurable.of_eval
  intro i
  have he : {z : Source Y n | scheduleFlags (fun j => len j z) n (A z) i.1 = true} =
      ⋃ j : ℕ, {z | j ∈ A z ∧ j ≤ i.1.val ∧ i.1.val < j + len j z} := by
    ext z
    simp [scheduleFlags]
  have hm : MeasurableSet {z : Source Y n | scheduleFlags (fun j => len j z) n (A z) i.1 = true} := by
    rw [he]
    apply MeasurableSet.iUnion
    intro j
    exact (((MeasurableSet.of_discrete : MeasurableSet {T : Finset ℕ | j ∈ T}).preimage mA).inter
      ((MeasurableSet.const _).inter (measurableSet_lt measurable_const (measurable_const.add (ml j)))))
  have mT : Measurable (fun z : Source Y n => z.2.2 i.1) :=
    (measurable_pi_apply i.1).comp (measurable_snd.comp measurable_snd)
  change Measurable (fun z : Source Y n => _root_.cond (scheduleFlags (fun j => len j z) n (A z) i.1)
    (z.2.2 i.1).2 (z.2.2 i.1).1)
  convert (@Measurable.ite _ _ _ _ _ _ (fun z : Source Y n => scheduleFlags (fun j => len j z) n (A z) i.1 = true) (fun _ => instDecidableEqBool _ _) hm
    (measurable_snd.comp mT) (measurable_fst.comp mT)) using 1
  funext z
  by_cases h : scheduleFlags (fun j => len j z) n (A z) i.1 = true
  · simp [h]
  · have hf := Bool.eq_false_iff.mpr h
    simp [hf]

end RareGroupedIndependence

namespace RareGroupedIndependence
open RareRawPathLaw RareRawRN

def wordAt {Y : Type*} : (n : ℕ) → Word Y n → Fin n → Y
  | 0, _, i => Fin.elim0 i
  | n+1, w, i => Fin.cases w.1 (wordAt n w.2) i

def wordOf {Y : Type*} : (n : ℕ) → (Fin n → Y) → Word Y n
  | 0, _ => PUnit.unit
  | n+1, w => (w 0,wordOf n (fun i => w i.succ))

theorem wordAt_wordOf {Y : Type*} (n : ℕ) (w : Fin n → Y) :
    wordAt n (wordOf n w) = w := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrFun (ih (fun j => w j.succ)) j

theorem wordAt_render {Y : Type*} (n : ℕ) (w : Word (Y×Y) n) (b : Fin n → Bool) (i : Fin n) :
    wordAt n (render n b w) i = _root_.cond (b i) (wordAt n w i).2 (wordAt n w i).1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih w.2 (fun j => b j.succ) j

/-- No latent marks are part of the output. Each unlabelled group word is the
pushforward of the physically disjoint source bank indexed by that group. -/
theorem factor_actual_grouped {Ω G Y : Type*} [MeasurableSpace Ω] [Fintype G] [DecidableEq G]
    [MeasurableSpace Y] (ρ : Measure Ω) (n D : ℕ) (hD : 0 < D)
    (grp : ℕ → G) (I : Finset ℕ)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool)
    (tape : Ω → Word (Y×Y) n)
    (bank : G → Ω → Source Y n)
    (mbank : ∀ g, Measurable (bank g)) (hind : iIndepFun bank ρ)
    (hstart : ∀ j < n, ∀ w, (bank (grp j) w).1 j = suppressStart I coin (j,(false,0)) w)
    (hmark : ∀ j < n, ∀ w, (bank (grp j) w).2.1 j = visitLen D hD coin w j)
    (htape : ∀ i : Fin n, ∀ w, (bank (grp i) w).2.2 i = wordAt n (tape w) i)
    (hfit : ∀ j i, j ∉ I → j ≤ i → i < j+D → i<n → grp j = grp i) :
    ρ.map (fun w g (i : {i : Fin n // grp i = g}) =>
      wordAt n (groupedRaw D hD (suppressStart I coin) grp n (w,tape w)) i.1) =
    Measure.pi (fun g => ρ.map (localObs n grp g ∘ bank g)) := by
  classical
  have he (w : Ω) (g : G) (i : {i : Fin n // grp i = g}) :
      wordAt n (groupedRaw D hD (suppressStart I coin) grp n (w,tape w)) i.1 =
        localObs n grp g (bank g w) i := by
    let st (j : ℕ) := suppressStart I coin (j,(false,0)) w
    let len (j : ℕ) := visitLen D hD (suppressStart I coin) w j
    have hstop (j : ℕ) (hj : j ∈ I) : st j = false := by simp [st, suppressStart, hj]
    have hfit' (j k : ℕ) (hj : j ∉ I) (hjk : j≤k) (hl : k<j+len j) (hk : k<n) :
        grp j = grp k := by
      have hD' := (visitLen_spec D hD (suppressStart I coin) w j).2.1
      exact hfit j k hj hjk (by change len j ≤ D at hD'; omega) hk
    have hf := flag_eq_local I st len grp n hstop hfit' i.1
    have hG := i.2
    have hcomp := flag_of_local_congr st (bank g w).1 len (bank g w).2.1 grp n i.1
      (fun j hj hg => by
        have hh := hstart j hj w
        rw [hg,hG] at hh
        exact hh.symm)
      (fun j hj hg _ => by
        have hh := hmark j hj w
        rw [hg,hG] at hh
        exact (suppressStart_visitLen I D hD coin w j).trans hh.symm)
    have ht := htape i.1 w
    rw [hG] at ht
    unfold groupedRaw localObs
    simp only [wordAt_render]
    change _root_.cond (scheduleFlags len n (grouped st len grp n) i.1)
      (wordAt n (tape w) i.1).2 (wordAt n (tape w) i.1).1 = _
    rw [hf,hcomp,hG,ht]
  have mLocal (g : G) := localObs_measurable (Y:=Y) n grp g
  have hMap := (hind.comp _ mLocal).map_fun_eq_pi_map
    (fun g => ((mLocal g).comp (mbank g)).aemeasurable)
  convert hMap using 2
  funext w g i
  exact he w g i
end RareGroupedIndependence

namespace RareGroupedIndependence
open RareRawPathLaw RareRawRN

/-- Continuation coins belong to the origin's bank, not the physical-time
bank; this distinction is essential for disjointness near the cut. -/
def joinCoin {Ω G : Type*} (grp : ℕ → G)
    (localCoin : G → (ℕ × (Bool × ℕ)) → Ω → Bool)
    (k : ℕ × (Bool × ℕ)) (w : G → Ω) : Bool :=
  localCoin (grp (if k.2.1 then k.2.2 else k.1)) k
    (w (grp (if k.2.1 then k.2.2 else k.1)))

theorem joinCoin_mark {Ω G : Type*} (grp : ℕ → G)
    (localCoin : G → (ℕ × (Bool × ℕ)) → Ω → Bool)
    (D : ℕ) (hD : 0<D) (w : G → Ω) (j : ℕ) :
    visitLen D hD (joinCoin grp localCoin) w j =
      visitLen D hD (localCoin (grp j)) (w (grp j)) j := by
  unfold visitLen
  apply Nat.find_congr'
  intro l
  simp [joinCoin]

theorem factor_group_product {Ω G Y : Type*} [MeasurableSpace Ω] [Fintype G] [DecidableEq G]
    [MeasurableSpace Y] (μ : G → Measure Ω) [∀ g, IsProbabilityMeasure (μ g)]
    (n D : ℕ) (hD : 0<D) (grp : ℕ → G) (I : Finset ℕ)
    (localCoin : G → (ℕ × (Bool × ℕ)) → Ω → Bool)
    (mlocal : ∀ g k, Measurable (localCoin g k))
    (localTape : G → Fin n → Ω → Y×Y) (mTape : ∀ g i, Measurable (localTape g i))
    (hfit : ∀ j i, j ∉ I → j ≤ i → i < j+D → i<n → grp j = grp i) :
    let B (g : G) (w : Ω) : Source Y n :=
      (fun j => suppressStart I (localCoin g) (j,(false,0)) w,
       (fun j => visitLen D hD (localCoin g) w j, fun i => localTape g i w))
    (Measure.pi μ).map (fun w g (i : {i : Fin n // grp i = g}) =>
      wordAt n (groupedRaw D hD (suppressStart I (joinCoin grp localCoin)) grp n
        (w,wordOf n (fun i : Fin n => localTape (grp i) i (w (grp i))))) i.1) =
      Measure.pi (fun g => (μ g).map (localObs n grp g ∘ B g)) := by
  classical
  let B (g : G) (w : Ω) : Source Y n :=
      (fun j => suppressStart I (localCoin g) (j,(false,0)) w,
       (fun j => visitLen D hD (localCoin g) w j, fun i => localTape g i w))
  have mB (g : G) : Measurable (B g) := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro j
      by_cases hj : j ∈ I
      · have hh : (fun w => (B g w).1 j) = fun _ => false := by
          funext w; simp [B,suppressStart,hj]
        rw [hh]; exact measurable_const
      · have hh : (fun w => (B g w).1 j) = localCoin g (j,(false,0)) := by
          funext w; simp [B,suppressStart,hj]
        rw [hh]; exact mlocal g _
    · exact (Measurable.of_eval (fun j => visitLen_measurable D hD (localCoin g) (mlocal g) j)).prodMk
        (Measurable.of_eval (mTape g))
  let bank (g : G) (w : G → Ω) := B g (w g)
  have mbank (g : G) : Measurable (bank g) := (mB g).comp (measurable_pi_apply g)
  have ibank : iIndepFun bank (Measure.pi μ) := iIndepFun_pi (fun g => (mB g).aemeasurable)
  let tape (w : G → Ω) := wordOf n (fun i : Fin n => localTape (grp i) i (w (grp i)))
  have h := factor_actual_grouped (Measure.pi μ) n D hD grp I (joinCoin grp localCoin) tape
    bank mbank ibank (fun j _ w => by simp [bank,B,suppressStart,joinCoin])
    (fun j _ w => (joinCoin_mark grp localCoin D hD w j).symm)
    (fun i w => by simp [bank,B,tape,wordAt_wordOf]) hfit
  change _ = Measure.pi (fun g => (μ g).map (localObs n grp g ∘ B g))
  change _ = _ at h
  rw [h]
  congr 1
  funext g
  have hh : localObs n grp g ∘ bank g = (localObs n grp g ∘ B g) ∘ (fun w : G → Ω => w g) := rfl
  rw [hh, ← Measure.map_map ((localObs_measurable n grp g).comp (mB g)) (measurable_pi_apply g)]
  rw [Measure.pi_map_eval]
  simp
end RareGroupedIndependence
