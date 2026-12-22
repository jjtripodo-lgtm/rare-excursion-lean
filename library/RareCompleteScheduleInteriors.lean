module

public import RareScheduledAffineEvent

@[expose] public section

namespace RarePhysicalFamilyApprox
open RareGroupedSource
open MeasureTheory Set ProbabilityTheory

theorem relabel_start_image {G H : Type*} {N : ℕ} {obsGrp : Fin N → G}
    (L : Layout obsGrp) (e : G ↪ H) (k : G) :
    (L.relabel e).start (e k) = L.start k := by
  classical
  have he : ∃ j, e j=e k := ⟨k,rfl⟩
  change (if h : ∃ j, e j=e k then L.start (Classical.choose h) else 0) = _
  rw [dite_eq_left he,e.injective (Classical.choose_spec he)]

theorem relabel_size_image {G H : Type*} {N : ℕ} {obsGrp : Fin N → G}
    (L : Layout obsGrp) (e : G ↪ H) (k : G) :
    (L.relabel e).size (e k) = L.size k := by
  classical
  have he : ∃ j, e j=e k := ⟨k,rfl⟩
  change (if h : ∃ j, e j=e k then L.size (Classical.choose h) else 0) = _
  rw [dite_eq_left he,e.injective (Classical.choose_spec he)]

private theorem layout_cast_start {G : Type*} {N : ℕ} {x y : Fin N → G}
    (he : x=y) (L : Layout x) (g : G) :
    (cast (congrArg Layout he) L).start g = L.start g := by cases he; rfl

private theorem layout_cast_size' {G : Type*} {N : ℕ} {x y : Fin N → G}
    (he : x=y) (L : Layout x) (g : G) :
    (cast (congrArg Layout he) L).size g = L.size g := by cases he; rfl

theorem complete_interior_layout (N B D : ℕ) (hB : 0<B)
    (g : Fin (N/B+1)) (hg : g.val < N/B) :
    let k := ordinaryLabel N B D g
    let L := selectedScheduleLayout N B D hB true
    L.start k = g.val*B ∧ L.size k = B := by
  change (cast (congrArg Layout (ordinary_labels N B D))
      ((quotientLayout N B hB).relabel (ordinaryLabel N B D))).start (ordinaryLabel N B D g) = _ ∧
    (cast (congrArg Layout (ordinary_labels N B D))
      ((quotientLayout N B hB).relabel (ordinaryLabel N B D))).size (ordinaryLabel N B D g) = B
  rw [layout_cast_start (ordinary_labels N B D),layout_cast_size' (ordinary_labels N B D),
    relabel_start_image,relabel_size_image]
  change g.val*B=g.val*B ∧ min B (N-g.val*B)=B
  refine ⟨rfl,min_eq_left ?_⟩
  have hmul := (Nat.mul_le_mul_right B (Nat.succ_le_of_lt hg)).trans (Nat.div_mul_le_self N B)
  rw [Nat.succ_eq_add_one,Nat.add_mul,one_mul] at hmul
  omega

theorem scheduleGroup_interior_label_iff (N B D j : ℕ) (hj : j≤N)
    (g : Fin (N/B+1)) :
    scheduleGroup N B D j = ordinaryLabel N B D g ↔
      j/B=g.val ∧ j%B < B-D := by
  unfold scheduleGroup
  simp only [min_eq_left hj]
  split
  next h =>
    have hJ : j≤N+D := by omega
    constructor
    · intro he
      have hd := congrArg (fun t : ScheduleG N B D => t.2.val) he
      change min j (N+D)/B=g.val at hd
      rw [min_eq_left hJ] at hd
      exact ⟨hd,h⟩
    · rintro ⟨hd,_⟩
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change min j (N+D)/B=g.val
        rw [min_eq_left hJ,hd]
  next h =>
    constructor
    · intro he
      exact False.elim (Bool.noConfusion (congrArg Prod.fst he))
    · rintro ⟨_,hc⟩
      exact False.elim (h hc)

/-- Every complete selected interior is the same finite experiment, with
precisely the first B−D local locations eligible to start. -/
theorem complete_interior_starts (N B D : ℕ) (hB : 0<B) (hD : D≤B)
    (g : Fin (N/B+1)) (hg : g.val<N/B) :
    selectedScheduleStarts N B D hB true (ordinaryLabel N B D g) =
      Finset.range (B-D) := by
  classical
  let k := ordinaryLabel N B D g
  let L := selectedScheduleLayout N B D hB true
  have hl := (complete_interior_layout N B D hB g hg).1
  change L.start k=g.val*B at hl
  change (if k.1=true then localAllowed L (allScheduleStarts N B D)
    (scheduleGroup N B D) k else ∅) = _
  have hk : k.1=true := rfl
  rw [ite_eq_left hk]
  unfold localAllowed
  rw [hl]
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hjA,hlabel⟩ := Finset.mem_filter.mp hj
    have hjN := Finset.mem_range.mp ((Finset.mem_sdiff.mp hjA).1)
    obtain ⟨hdiv,hmod⟩ := (scheduleGroup_interior_label_iff N B D j hjN.le g).1 hlabel
    have hrep := Nat.div_add_mod j B
    rw [hdiv,Nat.mul_comm B g.val] at hrep
    exact Finset.mem_range.mpr (by omega)
  · intro hi
    have hi' := Finset.mem_range.mp hi
    let j := g.val*B+i
    have hjN : j<N := by
      have hmul := (Nat.mul_le_mul_right B (Nat.succ_le_of_lt hg)).trans (Nat.div_mul_le_self N B)
      rw [Nat.succ_eq_add_one,Nat.add_mul,one_mul] at hmul
      change g.val*B+i < N
      omega
    have hcut : j < N/B*B-D := by
      have hmul := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hg)
      rw [Nat.succ_eq_add_one,Nat.add_mul,one_mul] at hmul
      change g.val*B+i<N/B*B-D
      omega
    have hA : j ∈ allScheduleStarts N B D := by
      apply Finset.mem_sdiff.mpr
      exact ⟨Finset.mem_range.mpr hjN,fun he => (Nat.not_le_of_lt hcut) (Finset.mem_Ico.mp he).1⟩
    have hdiv : j/B = g.val := by
      apply Nat.div_eq_of_lt_le (by dsimp [j]; omega)
      rw [Nat.add_mul,one_mul]
      dsimp [j]
      omega
    have hmod : j%B=i := by
      have hrep := Nat.div_add_mod j B
      rw [hdiv,Nat.mul_comm B g.val] at hrep
      have he : j=g.val*B+i := rfl
      omega
    have hlabel : scheduleGroup N B D j=k :=
      (scheduleGroup_interior_label_iff N B D j hjN.le g).2
        ⟨hdiv,by rw [hmod]; exact hi'⟩
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hA,hlabel⟩,by dsimp [j]; omega⟩

end RarePhysicalFamilyApprox

namespace RarePhysicalFamilyApprox
open RareGroupedSource RareGroupLikelihood RareGroupEnvelope RareActualCappedVisit
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal

theorem residual_interior_starts_empty (N B D : ℕ) (hB : 0<B)
    (g : ScheduleG N B D) (hg : g.1=true) (hres : N/B ≤ g.2.val) :
    selectedScheduleStarts N B D hB true g = ∅ := by
  classical
  unfold selectedScheduleStarts
  rw [ite_eq_left hg]
  unfold localAllowed
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨j,hj,_⟩ := Finset.mem_image.mp hi
  obtain ⟨hjA,he⟩ := Finset.mem_filter.mp hj
  have jN := Finset.mem_range.mp (Finset.mem_sdiff.mp hjA).1
  have hjT : j < N/B*B-D := by
    by_contra! hn
    exact (Finset.mem_sdiff.mp hjA).2 (Finset.mem_Ico.mpr ⟨hn,jN⟩)
  have hjq : j/B < N/B := (Nat.div_lt_iff_lt_mul hB).2 (by omega)
  unfold scheduleGroup at he
  simp only [min_eq_left jN.le] at he
  split at he
  next h =>
    have he' := congrArg (fun p : ScheduleG N B D => p.2.val) he
    change min j (N+D)/B=g.2.val at he'
    rw [min_eq_left (by omega : j≤N+D)] at he'
    omega
  next h =>
    have e := congrArg Prod.fst he
    rw [hg] at e
    exact Bool.noConfusion e

/-- The exact interior error sum on the implemented schedule is the
number of full blocks times the one full-block cost. Residual and
unselected fibers are null. -/
theorem schedule_interior_cost_exact {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (r : Y → ℝ) (a q : ℝ) (N B d : ℕ) (hB : 0<B) (hD : d+1≤B)
    (y₀ : Y) :
    groupCostSum μ r a q N B d hB true y₀ =
      (N/B:ℕ) * (physicalGroupCost μ r a q B d (Finset.range (B-(d+1))) y₀).toReal := by
  classical
  let D := d+1
  let L := selectedScheduleLayout N B D hB true
  let Ag := selectedScheduleStarts N B D hB true
  let c := (physicalGroupCost μ r a q B d (Finset.range (B-D)) y₀).toReal
  let Q : Finset (ScheduleG N B D) :=
    Finset.univ.filter (fun g => g.1=true ∧ g.2.val < N/B)
  have hh (g : ScheduleG N B D) :
      (if g.1=true then (physicalGroupCost μ r a q (L.size g) d (Ag g) y₀).toReal else 0) =
        if g∈Q then c else 0 := by
    have hm : g ∈ Q ↔ g.1=true ∧ g.2.val < N/B := by simp [Q]
    by_cases hg : g.1=true
    · by_cases hk : g.2.val < N/B
      · let j : Fin (N/B+1) := ⟨g.2.val,Nat.lt_succ_of_lt hk⟩
        have hj : ordinaryLabel N B D j=g := Prod.ext hg.symm (Fin.ext rfl)
        have hhG := (complete_interior_layout N B D hB j hk).2
        have hhA := complete_interior_starts N B D hB hD j hk
        rw [hj] at hhG hhA
        change L.size g=B at hhG
        change Ag g=Finset.range (B-D) at hhA
        simp only [ite_eq_left hg,ite_eq_left (hm.mpr ⟨hg,hk⟩),hhG,hhA,c]
      · have hem : Ag g=∅ := residual_interior_starts_empty N B D hB g hg (Nat.le_of_not_lt hk)
        have hQ : g∉Q := fun h => hk ((hm.mp h).2)
        simp [hg,hQ,hem,physicalGroupCost,RareStripHellinger.sqH,component_empty]
    · have hQ : g∉Q := fun h => hg ((hm.mp h).1)
      simp [hg,hQ]
  have hcard : Q.card = N/B := by
    let w : Fin (N/B) ↪ ScheduleG N B D :=
      ⟨fun j => ordinaryLabel N B D ⟨j.val,Nat.lt_succ_of_lt j.isLt⟩,
        fun j k he => Fin.ext (congrArg (fun g : ScheduleG N B D => g.2.val) he)⟩
    have hQ : Q = Finset.univ.map w := by
      ext g
      simp only [Q,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
      constructor
      · rintro ⟨hg,hv⟩
        exact ⟨⟨g.2.val,hv⟩,Prod.ext hg.symm (Fin.ext rfl)⟩
      · rintro ⟨j,rfl⟩
        exact ⟨rfl,j.isLt⟩
    rw [hQ,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  change (∑ g, if g.1=true then (physicalGroupCost μ r a q (L.size g) d (Ag g) y₀).toReal else 0) = _
  simp_rw [hh]
  rw [← Finset.sum_filter,show (Finset.univ.filter (· ∈ Q)) = Q by ext; simp]
  simp [hcard,c,D]

end RarePhysicalFamilyApprox
