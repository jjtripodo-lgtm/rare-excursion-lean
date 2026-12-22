module

public import RareLeCamNullCuts
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace RareRectangles

abbrev X (k : ℕ) := Fin k → ℝ
abbrev Label (k m : ℕ) := Option (Fin k → Fin m → Bool)

instance labelMeasurableSpace (k m : ℕ) : MeasurableSpace (Label k m) := ⊤
instance labelMeasurableSingleton (k m : ℕ) : MeasurableSingletonClass (Label k m) := ⟨fun _ => trivial⟩

noncomputable def label {k m : ℕ} (C : ℝ) (cuts : Fin m → ℝ) (x : X k) : Label k m := by
  classical
  exact if ∀ i, x i ≤ C then some (fun i j => decide (x i ≤ cuts j)) else none

theorem label_measurable {k m : ℕ} (C : ℝ) (cuts : Fin m → ℝ) : Measurable (label (k:=k) C cuts) := by
  classical
  unfold label
  have hM : MeasurableSet {x : X k | ∀ i, x i ≤ C} := by
    rw [show {x : X k | ∀ i, x i ≤ C} = ⋂ i, {x | x i ≤ C} from by ext x; simp]
    exact MeasurableSet.iInter (fun i => measurableSet_le (measurable_pi_apply i) measurable_const)
  refine Measurable.ite hM ((measurable_of_countable some).comp ?_) measurable_const
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  rw [show (fun x : X k => decide (x i ≤ cuts j)) = (fun x : X k => if x i ≤ cuts j then true else false) by
    funext x; by_cases hx : x i ≤ cuts j <;> simp [hx]]
  exact
    (show Measurable (fun x : X k => if x i ≤ cuts j then true else false) from
      Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
        measurable_const measurable_const)

theorem label_null_iff {k m : ℕ} (C : ℝ) (cuts : Fin m → ℝ) (x : X k) :
    label C cuts x = none ↔ ∃ i, C < x i := by
  classical
  unfold label
  split
  next h => simp [not_lt_of_ge (h _)]
  next h => simpa only [true_iff,not_forall,not_le] using h

theorem label_some_iff {k m : ℕ} (C : ℝ) (cuts : Fin m → ℝ) (x : X k)
    (s : Fin k → Fin m → Bool) :
    label C cuts x = some s ↔ (∀ i, x i ≤ C) ∧ ∀ i j, decide (x i ≤ cuts j) = s i j := by
  classical
  unfold label
  split
  next h =>
    simp only [Option.some.injEq]
    exact ⟨fun e => ⟨h,fun i j => congrFun (congrFun e i) j⟩,fun e => funext fun i => funext (e.2 i)⟩
  next h => simp [h]

noncomputable def fac {k m : ℕ} (C : ℝ) (cuts : Fin m → ℝ) (s : Fin k → Fin m → Bool) :
    List (X k → ℝ) :=
  (Finset.univ.toList.map (fun i : Fin k => fun x => C-x i)) ++
    Finset.univ.toList.map (fun p : Fin k × Fin m => fun x =>
      if s p.1 p.2 then cuts p.2-x p.1 else x p.1-cuts p.2)

theorem facet_info {k m : ℕ} (C : ℝ) (cuts : Fin m → ℝ) (s : Fin k → Fin m → Bool)
    {g : X k → ℝ} (hg : g ∈ fac C cuts s) :
    Continuous g ∧ ∃ i : Fin k, ∃ z ∈ insert C (Set.range cuts),
      ∀ x, g x = 0 ↔ x i = z := by
  simp only [fac,List.mem_append,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and] at hg
  rcases hg with ⟨i,rfl⟩ | ⟨⟨i,j⟩,rfl⟩
  · exact ⟨continuous_const.sub (continuous_apply i),i,C,mem_insert _ _,fun x => by simp only [sub_eq_zero,eq_comm]⟩
  · cases hs : s i j <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact ⟨(continuous_apply i).sub continuous_const,i,cuts j,Or.inr (mem_range_self j),fun x => by simp only [sub_eq_zero,eq_comm]⟩
    · exact ⟨continuous_const.sub (continuous_apply i),i,cuts j,Or.inr (mem_range_self j),fun x => by simp only [sub_eq_zero,eq_comm]⟩

theorem facet_in {k m : ℕ} (C : ℝ) (cuts : Fin m → ℝ) (s : Fin k → Fin m → Bool)
    (x : X k) (h : ∀ g ∈ fac C cuts s, 0 < g x) : label C cuts x = some s := by
  classical
  apply (label_some_iff C cuts x s).mpr
  constructor
  · intro i
    have hM : (fun x : X k => C-x i) ∈ fac C cuts s := by
      simp [fac,List.mem_map]
    linarith [h _ hM]
  · intro i j
    have hM : (fun x : X k => if s i j then cuts j-x i else x i-cuts j) ∈ fac C cuts s := by
      simp [fac,List.mem_map]
    have hh := h _ hM
    cases hs : s i j
    · simp [hs] at hh
      simp [show ¬x i ≤ cuts j by linarith]
    · simp [hs] at hh
      simp [show x i ≤ cuts j by linarith]

theorem facet_out {k m : ℕ} (C : ℝ) (cuts : Fin m → ℝ) (s : Fin k → Fin m → Bool)
    (x : X k) (h : label C cuts x = some s) (g : X k → ℝ) (hg : g∈fac C cuts s) :
    0 ≤ g x := by
  classical
  obtain ⟨hCap,hCut⟩ := (label_some_iff C cuts x s).mp h
  simp only [fac,List.mem_append,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and] at hg
  rcases hg with ⟨i,rfl⟩ | ⟨⟨i,j⟩,rfl⟩
  · exact sub_nonneg.mpr (hCap i)
  · have hh := hCut i j
    cases hs : s i j
    · simp [hs] at hh ⊢
      exact le_of_lt hh
    · simp [hs] at hh ⊢
      exact hh


theorem same_label_close {k m : ℕ} {C δ : ℝ} (hδ : 0 < δ) (hC : C ≤ (m:ℝ)*δ)
    (cuts : Fin m → ℝ) (hc : ∀ j : Fin m, (j:ℝ)*δ < cuts j ∧ cuts j < ((j:ℝ)+1)*δ)
    (x y : X k) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (s : Fin k → Fin m → Bool) (hxs : label C cuts x = some s) (hys : label C cuts y = some s) :
    ∀ i, |x i-y i| ≤ 2*δ := by
  classical
  have aux (x y : X k) (hx : ∀ i, 0 ≤ x i)
      (hxs : label C cuts x = some s) (hys : label C cuts y = some s) (i : Fin k) : y i-x i ≤ 2*δ := by
    obtain ⟨_, hxC⟩ := (label_some_iff C cuts x s).mp hxs
    obtain ⟨hyC, hyCut⟩ := (label_some_iff C cuts y s).mp hys
    by_contra! hn
    let j := ⌊x i/δ⌋₊ + 1
    have hjUp : (j:ℝ)*δ ≤ x i+δ := by
      have h := Nat.floor_le (div_nonneg (hx i) hδ.le)
      have hh := (le_div_iff₀ hδ).mp h
      dsimp [j]
      push_cast
      linarith
    have hjDn : x i < (j:ℝ)*δ := by
      have h := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (x i/δ))
      simpa [j,Nat.cast_add,Nat.cast_one] using h
    have hjm : j<m := by
      by_contra! h
      have h' : (m:ℝ) ≤ (j:ℝ) := by exact_mod_cast h
      have h'' := mul_le_mul_of_nonneg_right h' hδ.le
      linarith [hyC i]
    let j' : Fin m := ⟨j,hjm⟩
    have hj' := hc j'
    have hcutx : x i ≤ cuts j' := by
      exact (hjDn.trans hj'.1).le
    have hcuty : ¬ y i ≤ cuts j' := by
      have he : ((j':ℝ)+1)*δ ≤ x i+2*δ := by
        change ((j:ℝ)+1)*δ ≤ _
        linarith
      exact not_le_of_gt (hj'.2.trans_le he |>.trans (by linarith))
    have hEq := (hxC i j').trans (hyCut i j').symm
    simp [hcutx,hcuty] at hEq
  intro i
  rw [abs_le]
  exact ⟨by linarith [aux x y hx hxs hys i],aux y x hy hys hxs i⟩

theorem exists_cuts {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (ν : Measure Ω) [IsFiniteMeasure ν] (V : Ω → X k) (hV : Measurable V)
    {δ M : ℝ} (hδ : 0 < δ) :
    ∃ (C : ℝ) (m : ℕ) (cuts : Fin m → ℝ), M < C ∧ C ≤ (m:ℝ)*δ ∧
      (∀ j : Fin m, (j:ℝ)*δ < cuts j ∧ cuts j < ((j:ℝ)+1)*δ) ∧
      ∀ i (z : ℝ), z ∈ insert C (Set.range cuts) → ν {x | V x i = z} = 0 := by
  classical
  let Y (i : Fin k) (x : Ω) := V x i
  have hY (i : Fin k) : Measurable (Y i) := (measurable_pi_apply i).comp hV
  obtain ⟨C,hC,hCn⟩ := RareLeCamQuantization.exists_common_null_cut ν Y hY (show M < M+1 by linarith)
  let m : ℕ := ⌊C/δ⌋₊ + 1
  have hm : C ≤ (m:ℝ)*δ := by
    have hh := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (C/δ))
    simpa [m,Nat.cast_add,Nat.cast_one] using hh.le
  have contains (j : Fin m) : (j:ℝ)*δ < ((j:ℝ)+1)*δ := by linarith
  choose cuts hcuts hzero using fun j : Fin m =>
    RareLeCamQuantization.exists_common_null_cut ν Y hY (contains j)
  refine ⟨C,m,cuts,hC.1,hm,hcuts,?_⟩
  intro i z hz
  rcases hz with rfl | ⟨j,rfl⟩
  · exact hCn i
  · exact hzero j i


end RareRectangles
