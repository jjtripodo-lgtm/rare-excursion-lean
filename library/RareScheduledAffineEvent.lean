module

public import RarePhysicalFamilyLayout

@[expose] public section

namespace RarePhysicalFamilyApprox
open RareGroupedSource RareMaskDensity RareGroupLikelihood RareHellingerProduct
  RareRawPathLaw RareRawRN RareWordCoordinates RareShiftedGroup
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable def groupCostSum {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (r : Y → ℝ) (a q : ℝ) (N B d : ℕ) (hB : 0<B)
    (b : Bool) (y₀ : Y) : ℝ :=
  let D := d+1
  let L := selectedScheduleLayout N B D hB b
  let Ag := selectedScheduleStarts N B D hB b
  ∑ g, if g.1=b then (physicalGroupCost μ r a q (L.size g) d (Ag g) y₀).toReal else 0

noncomputable def stripAffineCostSum {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (r : Y → ℝ) (a q : ℝ) (N B d : ℕ) (hB : 0<B)
    (y₀ : Y) : ℝ :=
  let D := d+1
  let L := selectedScheduleLayout N B D hB false
  let Ag := selectedScheduleStarts N B D hB false
  ∑ g, if g.1=false then cost (Measure.pi (fun _ : Fin (L.size g) => μ))
    (groupAffine r a q (L.size g) d (Ag g) y₀) (fun _ => 1) else 0

noncomputable def interiorAffineLaw {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (r : Y → ℝ) (a q : ℝ) (N B d : ℕ) (hB : 0<B)
    (y₀ : Y) : Measure (Fin N → Y) :=
  let D := d+1
  let L := selectedScheduleLayout N B D hB true
  let Ag := selectedScheduleStarts N B D hB true
  (Measure.pi (fun g => (Measure.pi (fun _ : Fin (L.size g) => μ)).withDensity
    (fun y => ENNReal.ofReal (if g.1=true then groupAffine r a q (L.size g) d (Ag g) y₀ y else 1)))).map
    (flatten L)

/-- Original stationary unlabelled raw HMM versus the normalized affine
interior experiment for the literal periodic block/strip schedule. No
abstract strip-law discrepancy or layout premise remains. -/
theorem stationary_schedule_affine_event {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (N B d : ℕ) (hB : 0<B) (hDB : 2*(d+1)≤B)
    (coin : Key → Ω → Bool) (mc : ∀ k, Measurable (coin k)) (hi : iIndepFun coin ρ)
    (a q : ℝ) (ha : 0≤a) (ha1 : a≤1) (hq : 0≤q) (hq1 : q<1)
    (hm : ∀ k z, ρ (coin k ⁻¹' {z}) = transition a q k.2.1 z)
    (hsmall : (B:ℝ)*a≤1/2) (y₀ : Y)
    (S : Set (Fin N → Y)) (mS : MeasurableSet S) :
    |((observedWord (transition a q) μ ν (stationary a q) N).map (wordEquiv N)).real S -
      (interiorAffineLaw μ r a q N B d hB y₀).real S| ≤
      a/(1-q+a) + (N:ℝ)*a*q^(d+1) + ((2*(N/B+1):ℕ):ℝ)*((d+1:ℕ):ℝ)^2*a^2 +
      ((2*B:ℕ):ℝ)*a +
      (2*Real.sqrt (groupCostSum μ r a q N B d hB false y₀) +
        2*Real.sqrt (stripAffineCostSum μ r a q N B d hB y₀)) +
        2*Real.sqrt (groupCostSum μ r a q N B d hB true y₀) := by
  classical
  let D := d+1
  let A := allScheduleStarts N B D
  let grp := scheduleGroup N B D
  let pick (g : ScheduleG N B D) := g.1
  let L := selectedScheduleLayout N B D hB
  let Ag := selectedScheduleStarts N B D hB
  let C := 2*Real.sqrt (groupCostSum μ r a q N B d hB false y₀) +
    2*Real.sqrt (stripAffineCostSum μ r a q N B d hB y₀)
  have hD : 0<D := Nat.succ_pos _
  have hD' : D≤B := by change 2*D≤B at hDB; omega
  have hA (j : ℕ) : ρ (coin (j,(false,0)) ⁻¹' {true}) = ENNReal.ofReal a :=
    hm (j,(false,0)) true
  have hQ (k j : ℕ) : ρ (coin (k+j,(true,k)) ⁻¹' {true}) = ENNReal.ofReal q :=
    hm (k+j,(true,k)) true
  have HF (b : Bool) := schedule_physical_fit N B D d hB rfl hDB coin b
  have HG (b : Bool) (g : ScheduleG N B D) (hg : pick g=b) :=
    schedule_localAllowed_exact N B D hB hD hDB b g hg

  have Ge (b : Bool) (g : ScheduleG N B D) (hg : pick g=b) :
      subsetGroup A grp g = (Ag b g).map (offEmb ((L b).start g)) := by
    simpa only [Ag,selectedScheduleStarts,ite_eq_left hg,pick,L,allScheduleStarts,grp,A]
      using (HG b g hg).1
  have HR (b : Bool) (g : ScheduleG N B D) :
      Ag b g ⊆ Finset.range ((L b).size g) := by
    by_cases hg : pick g=b
    · simpa only [Ag,selectedScheduleStarts,ite_eq_left hg,pick,L,allScheduleStarts]
        using (HG b g hg).2.1
    · rw [show Ag b g=∅ from ite_eq_right hg]
      exact Finset.empty_subset _
  have HE (b : Bool) (g : ScheduleG N B D) (j : ℕ) (hj : j∈Ag b g) :
      j+D≤(L b).size g := by
    by_cases hg : pick g=b
    · exact (HG b g hg).2.2 j (by
        simpa only [Ag,selectedScheduleStarts,ite_eq_left hg,pick,L,allScheduleStarts] using hj)
    · rw [show Ag b g=∅ from ite_eq_right hg] at hj
      exact False.elim (Finset.notMem_empty j hj)
  have HS (b : Bool) (g : ScheduleG N B D) (hg : pick g=b) : ((Ag b g).card:ℝ)*a≤1/2 := by
    have hc : ((Ag b g).card:ℝ) ≤ (B:ℝ) := by exact_mod_cast scheduleStarts_card N B D hB hD hDB b g hg
    exact (mul_le_mul_of_nonneg_right hc ha).trans hsmall
  have hStrip (T : Set (Fin N → Y)) (mT : MeasurableSet T) :
      |(rendered μ ν ρ (partMask d N coin A grp pick false)).real T -
        (rendered μ ν ρ (fun _ (_ : Fin N) => false)).real T| ≤ C := by
    rw [background_rendered_eq μ ν ρ N]
    exact actual_family_background_event_bound μ ν ρ r mr ir hr h1 hν d N coin mc hi a q ha ha1 hq hq1.le
      hA hQ A grp pick false (scheduleObs N B D false) (L false) (Ag false) y₀ (HF false)
      (Ge false) (HR false) (HE false) (HS false) T mT
  have hh := stationary_affine_event_bound μ ν ρ r mr ir hr h1 hν d N coin mc hi
    a q ha ha1 hq hq1.le hq1 hm (terminalOmit N B D) grp pick (scheduleCuts N B D)
    (scheduleCuts_covers N B D hB hD') C hStrip (scheduleObs N B D true) (L true) (Ag true) y₀
    (HF true) (Ge true) (HR true) (HE true) (HS true) S mS
  refine hh.trans ?_
  have hc : ((scheduleCuts N B D).card:ℝ) ≤ ((2*(N/B+1):ℕ):ℝ) := by
    exact_mod_cast scheduleCuts_card N B D
  have ht : ((terminalOmit N B D).card:ℝ) ≤ ((2*B:ℕ):ℝ) := by
    exact_mod_cast terminalOmit_card N B D hB hD'
  have ec := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg (D:ℝ))) (sq_nonneg a)
  have et := mul_le_mul_of_nonneg_right ht ha
  change a/(1-q+a) + (N:ℝ)*a*q^(d+1) + ((scheduleCuts N B D).card:ℝ)*(D:ℝ)^2*a^2 +
    ((terminalOmit N B D).card:ℝ)*a + C + 2*Real.sqrt (groupCostSum μ r a q N B d hB true y₀) ≤ _
  change 2*(d+1) ≤ B at hDB
  dsimp only [C,D] at *
  linarith only [ec,et]

end RarePhysicalFamilyApprox
