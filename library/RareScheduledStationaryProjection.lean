module

public import RarePaddedAffineProduct
public import RareScheduledCostBounds
public import RareCompleteScheduleInteriors

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace RarePhysicalFamilyApprox
open RareAncillaryPadding RareGroupLikelihood RareHellingerProduct

noncomputable def stationaryInteriorLaw {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (a q : ℝ) (N B D : ℕ)
    (hB : 0<B) : Measure (ScheduleG N B D → ℕ → Y) :=
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  Measure.pi (fun g => P.withDensity
    (fun w => ENNReal.ofReal (stationaryAffine r a q (selectedScheduleStarts N B D hB true g) w)))

noncomputable def stationaryInteriorReadout {Y : Type*} (N B D : ℕ) (hB : 0<B)
    (w : ScheduleG N B D → ℕ → Y) : Fin N → Y :=
  let L := selectedScheduleLayout N B D hB true
  flatten L (fun g => observedPrefix (L.size g) (w g))

/- The true scheduled affine finite experiment, read out from infinite
stationary blocks using one parameter-independent projection. -/
set_option maxHeartbeats 600000 in
theorem stationary_projection_event {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ)
    (mr : Measurable r) (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    {a q : ℝ} (ha : 0≤a) (hq : 0<q) (hq1 : q<1) (N B d : ℕ)
    (hB : 0<B) (hDB : 2*(d+1)≤B) (haB : (B:ℝ)*a≤1/2) (y₀ : Y)
    (S : Set (Fin N → Y)) (mS : MeasurableSet S) :
    |(interiorAffineLaw μ r a q N B d hB y₀).real S -
      ((stationaryInteriorLaw μ r a q N B (d+1) hB).map (stationaryInteriorReadout N B (d+1) hB)).real S|
      ≤ 2*Real.sqrt ((2*(N/B+2):ℕ)*(2*(B:ℝ)*a*q^(d+1))) := by
  classical
  let D := d+1
  let I := ScheduleG N B D
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let L := selectedScheduleLayout N B D hB true
  let Ag := selectedScheduleStarts N B D hB true
  let F (g : I) (y : Fin (L.size g) → Y) := affine r a q (L.size g) d (Ag g) y₀ y
  let U (g : I) (w : ℕ → Y) := F g (observedPrefix (L.size g) w)
  let V (g : I) := stationaryAffine r a q (Ag g)
  let Dread (w : I → ℕ → Y) := stationaryInteriorReadout N B D hB w
  have hDp : 0<D := by dsimp [D]; omega
  have hDb : D≤B := by dsimp [D]; omega
  have hempty (g : I) (hg : g.1≠true) : Ag g=∅ := ite_eq_right hg
  have hc (g : I) : (Ag g).card ≤ B := by
    by_cases hg : g.1=true
    · exact scheduleStarts_card N B D hB hDp hDB true g hg
    · simp [hempty g hg]
  have hfit (g : I) (j : ℕ) (hj : j∈Ag g) : j+(d+1)≤L.size g := by
    by_cases hg : g.1=true
    · have he : Ag g=localAllowed L (allScheduleStarts N B D) (scheduleGroup N B D) g := ite_eq_left hg
      exact (schedule_localAllowed_exact N B D hB hDp hDB true g hg).2.2 j (he ▸ hj)
    · simp [hempty g hg] at hj
  have hs (g : I) : ((Ag g).card:ℝ)*a≤1/2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc g) ha).trans haB
  have H (g : I) := padded_affine_factor μ r mr hr ir h1 ha hq hq1 (L.size g) d (Ag g) y₀ (hfit g) (hs g)
  have mExt (j : ℕ) : Measurable (extendWord y₀ j) := by
    apply Measurable.of_eval
    intro k
    by_cases hk : k<j
    · simpa [extendWord,hk] using (measurable_pi_apply (⟨k,hk⟩ : Fin j) :
        Measurable (fun y : Fin j → Y => y ⟨k,hk⟩))
    · simp [extendWord,hk,measurable_const]
  have mF (g : I) : Measurable (F g) := by
    unfold F affine
    apply measurable_const.add
    apply Finset.measurable_sum
    intro i hi
    apply measurable_const.mul
    apply Measurable.sub_const
    have ms : Measurable (RareGroupEnvelope.single (RareActualCappedVisit.canonicalWeight q d)
        (fun l : Fin (d+1) => (l:ℕ)+1) r i) :=
      Finset.measurable_sum _ (fun l _ => measurable_const.mul
        (RareGroupComponentLp.measurable_visit r mr i ((l:ℕ)+1)))
    exact ms.comp (mExt (L.size g))
  let (g : I) : SigmaFinite ((Measure.pi (fun _ : Fin (L.size g) => μ)).withDensity
      (fun y => ENNReal.ofReal (F g y))) := by
    have e := physical_group_linear_density_normalized μ r ir hr h1 ha hq.le hq1.le (L.size g) d (Ag g)
      (hfit g) y₀ (hs g)
    have eI : Integrable (F g) (Measure.pi (fun _ : Fin (L.size g) => μ)) := e.2.1
    have eN (y : Fin (L.size g) → Y) : 0≤F g y := (by norm_num : (0:ℝ)≤1/2).trans (e.1 y)
    have eM : (∫ y, F g y ∂Measure.pi (fun _ : Fin (L.size g) => μ))=1 := e.2.2
    have hP : IsProbabilityMeasure ((Measure.pi (fun _ : Fin (L.size g) => μ)).withDensity
      (fun y => ENNReal.ofReal (F g y))) := ⟨by
        rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal eI (ae_of_all _ eN),
          eM,ENNReal.ofReal_one]⟩
    exact inferInstance
  have eObs : (Measure.pi (fun g => P.withDensity (fun w => ENNReal.ofReal (U g w)))).map Dread =
    interiorAffineLaw μ r a q N B d hB y₀ := by
    let pfx (w : I → ℕ → Y) (g : I) := observedPrefix (L.size g) (w g)
    have mPfx : Measurable pfx := Measurable.of_eval (fun g =>
      ((observedPrefix_law μ (L.size g)).measurable).comp (measurable_pi_apply g))
    have h' := projected_lift_product μ L.size (fun g y => ENNReal.ofReal (F g y))
      (fun g => (mF g).ennreal_ofReal)
    change _ = _
    have eD : Dread = flatten L ∘ pfx := rfl
    rw [eD,← Measure.map_map (flatten_measurable L) mPfx]
    change ((Measure.pi fun g => P.withDensity ((fun y => ENNReal.ofReal (F g y)) ∘
      observedPrefix (L.size g))).map pfx).map (flatten L) = _
    rw [h']
    unfold interiorAffineLaw
    congr 2
    funext g
    congr 1
    funext y
    by_cases hg : g.1=true
    · simp [F,affine,groupAffine,hg,L,Ag,D]
    · simp [F,affine,hempty g hg,hg]
  have mD : Measurable Dread := (flatten_measurable L).comp (Measurable.of_eval fun g =>
    ((observedPrefix_law μ (L.size g)).measurable).comp (measurable_pi_apply g))
  have HH := RareDensityLift.event_bound_product_signed_error (fun _ : I => P) U V
    (fun i => (H i).2.1) (fun i => (H i).2.2.2.2.1)
    (fun i => (H i).2.2.1) (fun i => (H i).2.2.2.2.2.1)
    (fun i => (H i).2.2.2.1) (fun i => (H i).2.2.2.2.2.2.1) (Dread ⁻¹' S) (mD mS)
  change |(interiorAffineLaw μ r a q N B d hB y₀).real S -
    ((Measure.pi (fun i => P.withDensity (fun w => ENNReal.ofReal (V i w)))).map Dread).real S| ≤ _
  rw [← eObs,map_measureReal_apply mD mS,map_measureReal_apply mD mS]
  refine HH.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
  calc
    _ ≤ ∑ _i : I, 2*(B:ℝ)*a*q^(d+1) := Finset.sum_le_sum (fun i _ =>
      (H i).2.2.2.2.2.2.2.trans (by
        have ec : ((Ag i).card:ℝ)≤B := by exact_mod_cast hc i
        gcongr))
    _ = (Fintype.card I:ℝ)*(2*(B:ℝ)*a*q^(d+1)) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast schedule_label_count N B D hB hDb) (by positivity)

end RarePhysicalFamilyApprox
