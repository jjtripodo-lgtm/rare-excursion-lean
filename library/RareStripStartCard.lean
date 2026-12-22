module

public import RarePhysicalFamilyLayout

@[expose] public section

namespace RarePhysicalFamilyApprox
open RareGroupedSource
open MeasureTheory Set ProbabilityTheory

/-- A selected boundary strip has at most D attempted-start sites, even
though its observation layout may contain additional null tape sites. -/
theorem strip_scheduleStarts_card (N B D : ℕ) (hB : 0<B) (hD : D≤B)
    (g : ScheduleG N B D) (hg : g.1=false) :
    (selectedScheduleStarts N B D hB false g).card ≤ D := by
  classical
  let A := allScheduleStarts N B D
  let J := subsetGroup A (scheduleGroup N B D) g
  let k := g.2.val
  have hJ : J ⊆ Finset.Ico (k*B-D) (k*B) := by
    intro j hj
    obtain ⟨hA,hg'⟩ := Finset.mem_filter.mp hj
    have hjN := (Finset.mem_range.mp (Finset.mem_sdiff.mp hA).1).le
    have hjDN : j+D ≤ N+D := by omega
    have hq : k=j/B+1 := by
      have h : scheduleGroup N B D j=g := hg'
      unfold scheduleGroup at h
      simp only [min_eq_left hjN] at h
      split at h
      next hs => exact False.elim (Bool.noConfusion ((congrArg Prod.fst h).trans hg))
      next hs =>
        have he := congrArg (fun v : ScheduleG N B D => v.2.val) h
        change min (j+D) (N+D)/B=k at he
        rw [min_eq_left hjDN,shifted_div_in_strip B D j hB hD (by omega)] at he
        exact he.symm
    have hLow : k*B≤j+D := by
      rw [hq,← shifted_div_in_strip B D j hB hD]
      · exact Nat.div_mul_le_self _ _
      · have h : scheduleGroup N B D j=g := hg'
        unfold scheduleGroup at h
        simp only [min_eq_left hjN] at h
        split at h
        next hs => exact False.elim (Bool.noConfusion ((congrArg Prod.fst h).trans hg))
        next hs => omega
    have hUp : j < k*B := by
      rw [hq,Nat.add_mul,one_mul]
      have hh := Nat.div_add_mod j B
      rw [Nat.mul_comm B (j/B)] at hh
      have hmod := Nat.mod_lt j hB
      omega
    exact Finset.mem_Ico.mpr ⟨by omega,hUp⟩
  have hcard : J.card≤D := (Finset.card_le_card hJ).trans (by rw [Nat.card_Ico]; omega)
  change (if g.1=false then J.image (fun j => j-(selectedScheduleLayout N B D hB false).start g) else ∅).card ≤ D
  rw [ite_eq_left hg]
  exact Finset.card_image_le.trans hcard

end RarePhysicalFamilyApprox
