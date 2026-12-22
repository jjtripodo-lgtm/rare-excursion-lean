module

public import RareScheduledCostBounds
public import RareStripStartCard

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators
namespace RarePhysicalFamilyApprox
open RareGroupLikelihood RareHellingerProduct RareStationaryStripBounds
open RareRawStationaryBlock

theorem stripAffineCostSum_bound {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ)
    (mr : Measurable r) (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    {q a K : ℝ} (hq : 0<q) (hq1 : q<1) (ha : 0≤a) (hK : 0≤K)
    (N B d : ℕ) (hB : 0<B) (hDB : 2*(d+1)≤B) (y₀ : Y) (haD : ((d+1:ℕ):ℝ)*a≤1)
    (hcost : ∀ s : ℕ, s≤d+1 → ∀ i : ℕ,
      cost (Measure.infinitePi (fun _ : ℕ => μ))
        (fun w => 1+((s:ℝ)*a)*(Z ((1-q)/q) i (fun j => q*r (w j))-1)) (fun _ => 1) ≤ K) :
    stripAffineCostSum μ r a q N B d hB y₀ ≤ (2*(N/B+2):ℕ)*K := by
  classical
  let D := d+1
  let L := selectedScheduleLayout N B D hB false
  let Ag := selectedScheduleStarts N B D hB false
  have hD : 0<D := by dsimp [D]; omega
  have hDb : D≤B := by dsimp [D]; omega
  have hs (g : ScheduleG N B D) (hg : g.1=false) :
      cost (Measure.pi (fun _ : Fin (L.size g) => μ)) (groupAffine r a q (L.size g) d (Ag g) y₀)
        (fun _ => 1) ≤ K := by
    have hlg := schedule_localAllowed_exact N B D hB hD hDB false g hg
    have eq : Ag g = localAllowed L (allScheduleStarts N B D) (scheduleGroup N B D) g :=
      ite_eq_left hg
    have hc := strip_scheduleStarts_card N B D hB hDb g hg
    have hc' : ((Ag g).card:ℝ) ≤ (D:ℝ) := by exact_mod_cast hc
    exact physical_strip_affine_cost μ r mr hr ir h1 hq hq1 d (L.size g) (Ag g) y₀
      (fun j hj => hlg.2.2 j (eq ▸ hj)) ha ((mul_le_mul_of_nonneg_right hc' ha).trans haD)
      hK (hcost (Ag g).card hc)
  calc
    _ ≤ ∑ _g : ScheduleG N B D, K := by
      unfold stripAffineCostSum
      apply Finset.sum_le_sum
      intro g _
      split
      next hg => exact hs g hg
      next _ => exact hK
    _ = (Fintype.card (ScheduleG N B D):ℝ)*K := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast schedule_label_count N B D hB hDb) hK

end RarePhysicalFamilyApprox
