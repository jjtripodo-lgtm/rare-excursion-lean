module

public import RareScheduledAffineEvent
public import RareStripScaledCosts

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators
namespace RarePhysicalFamilyApprox
open RareGroupLikelihood RareHellingerProduct

theorem schedule_label_count (N B D : ℕ) (hB : 0<B) (hD : D≤B) :
    Fintype.card (ScheduleG N B D) ≤ 2*(N/B+2) := by
  simp only [ScheduleG,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  have h := Nat.div_le_div_right (c := B) (Nat.add_le_add_left hD N)
  rw [Nat.add_div_right N hB] at h
  omega

theorem groupCostSum_bound {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ)
    (mr : Measurable r) (hr : ∀ y, 0≤r y) {a q R : ℝ}
    (ha : 0≤a) (ha1 : a≤1) (hq : 0<q) (hq1 : q<1) (hR : 0≤R) (hqr : q*R<1)
    {p : ℝ≥0∞} (hp : 1≤p) (hpf : p≠∞) (hp2 : p.toReal≤2)
    (hrn : eLpNorm r p μ ≤ ENNReal.ofReal R)
    (N B d : ℕ) (hB : 0<B) (hDB : 2*(d+1)≤B) (b : Bool) (y₀ : Y)
    (hsmall : (B:ℝ)*(a*(R+((1-q)*R)/(1-q*R)))≤1/2)
    (haB : (B:ℝ)*a≤1/2) :
    let K := R+((1-q)*R)/(1-q*R)
    groupCostSum μ r a q N B d hB b y₀ ≤
      (2*(N/B+2):ℕ) * (2*(1/2+K+2*K^2)^p.toReal*((B:ℝ)*a)^(2*p.toReal)) := by
  classical
  dsimp only
  let K := R+((1-q)*R)/(1-q*R)
  let E := 1/2+K+2*K^2
  let D := d+1
  let L := selectedScheduleLayout N B D hB b
  let Ag := selectedScheduleStarts N B D hB b
  let C := 2*E^p.toReal*((B:ℝ)*a)^(2*p.toReal)
  have hK : 0≤K := add_nonneg hR (div_nonneg (mul_nonneg (by linarith) hR) (by linarith))
  have hE : 0≤E := by dsimp [E]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have hD : 0<D := by dsimp [D]; omega
  have hDb : D≤B := by dsimp [D]; omega
  have hlt (g : ScheduleG N B D) (hg : g.1=b) :
      (physicalGroupCost μ r a q (L.size g) d (Ag g) y₀).toReal ≤ C := by
    have hlg := schedule_localAllowed_exact N B D hB hD hDB b g hg
    have eq : Ag g = localAllowed L (allScheduleStarts N B D) (scheduleGroup N B D) g :=
      ite_eq_left hg
    have hcard : ((Ag g).card:ℝ) ≤ B := by exact_mod_cast scheduleStarts_card N B D hB hD hDB b g hg
    have hs := (mul_le_mul_of_nonneg_right hcard (mul_nonneg ha hK)).trans hsmall
    have hs' := (mul_le_mul_of_nonneg_right hcard ha).trans haB
    have he := physical_group_hellinger_error μ r mr hr ha ha1 hq hq1 hR hqr hp hpf hp2 hrn
      (L.size g) d (Ag g) (eq.symm ▸ hlg.2.1)
      (fun j hj => hlg.2.2 j (eq ▸ hj)) y₀ hs hs'
    let X := E*(((Ag g).card:ℝ)*a)^2
    have hX : 0≤X := by dsimp [X]; positivity
    have e' : physicalGroupCost μ r a q (L.size g) d (Ag g) y₀ ≤ ENNReal.ofReal (2*X^p.toReal) := by
      rw [ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_rpow_of_nonneg hX ENNReal.toReal_nonneg]
      simpa [physicalGroupCost,X,E,K] using he
    have er := ENNReal.toReal_mono ENNReal.ofReal_ne_top e'
    rw [ENNReal.toReal_ofReal (by positivity)] at er
    refine er.trans ?_
    rw [show X^p.toReal = E^p.toReal * (((Ag g).card:ℝ)*a)^(2*p.toReal) by
      unfold X
      rw [Real.mul_rpow hE (sq_nonneg _),← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
      norm_num]
    dsimp [C]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hcard ha) (by positivity)) (by positivity)
  calc
    _ ≤ ∑ _g : ScheduleG N B D, C := by
      unfold groupCostSum
      apply Finset.sum_le_sum
      intro g _
      split
      next hg => exact hlt g hg
      next _ => exact hC
    _ = (Fintype.card (ScheduleG N B D):ℝ)*C := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast schedule_label_count N B D hB hDb) hC
end RarePhysicalFamilyApprox
