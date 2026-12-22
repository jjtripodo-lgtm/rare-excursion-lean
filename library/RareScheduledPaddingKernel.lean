module

public import RareScheduledStationaryProjection
public import RarePaddingKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
namespace RarePhysicalFamilyApprox
open RareAncillaryPadding RareGroupLikelihood RareHellingerProduct

noncomputable def scheduledPaddingKernel {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (N B D : ℕ) (hB : 0<B) :
    Kernel (Fin N → Y) (ScheduleG N B D → ℕ → Y) :=
  let L := selectedScheduleLayout N B D hB true
  appendKernel L.size μ ∘ₖ Kernel.deterministic (gather L) (gather_measurable L)

theorem schedule_padding_markov {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsProbabilityMeasure μ] (N B D : ℕ) (hB : 0<B) :
    IsMarkovKernel (scheduledPaddingKernel μ N B D hB) := by
  unfold scheduledPaddingKernel
  have := appendKernel_markov (selectedScheduleLayout N B D hB true).size μ
  infer_instance

-- Exact, parameter-independent reverse kernel for the finite affine approximation.
set_option maxHeartbeats 700000 in
theorem stationary_padding_event {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ)
    (mr : Measurable r) (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    {a q : ℝ} (ha : 0≤a) (hq : 0<q) (hq1 : q<1) (N B d : ℕ)
    (hB : 0<B) (hDB : 2*(d+1)≤B) (haB : (B:ℝ)*a≤1/2) (y₀ : Y)
    (S : Set (ScheduleG N B (d+1) → ℕ → Y)) (mS : MeasurableSet S) :
    |(scheduledPaddingKernel μ N B (d+1) hB ∘ₘ interiorAffineLaw μ r a q N B d hB y₀).real S -
      (stationaryInteriorLaw μ r a q N B (d+1) hB).real S|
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
  have eG : (interiorAffineLaw μ r a q N B d hB y₀).map (gather L) =
    Measure.pi (fun g => (Measure.pi (fun _ : Fin (L.size g) => μ)).withDensity
      (fun y => ENNReal.ofReal (F g y))) := by
    have eq : gather (Y:=Y) L ∘ flatten L=id := by
      funext y g j
      change flatten L y (L.enum g j).1 = y g j
      have hAux (i : Fin N) (k : I) (hk : scheduleObs N B D true i = k) :
          flatten L y i = y k ((L.enum k).symm ⟨i,hk⟩) := by
        subst k
        rfl
      rw [hAux _ _ (L.enum g j).2]
      exact congrArg (y g) ((L.enum g).symm_apply_apply j)
    unfold interiorAffineLaw
    change ((Measure.pi (fun g => (Measure.pi (fun _ : Fin (L.size g) => μ)).withDensity
      (fun y => ENNReal.ofReal (if g.1=true then groupAffine r a q (L.size g) d (Ag g) y₀ y else 1)))).map
        (flatten L)).map (gather L) = _
    rw [Measure.map_map (gather_measurable L) (flatten_measurable L),eq,Measure.map_id]
    congr 1
    funext g
    congr 1
    funext y
    by_cases hg : g.1=true
    · simp [F,affine,groupAffine,hg]
    · simp [F,affine,hempty g hg,hg]
  have HH := append_affine_event μ r mr hr ir h1 ha hq hq1 d L.size Ag y₀ hfit hs S mS
  change |((appendKernel L.size μ ∘ₖ Kernel.deterministic (gather L) (gather_measurable L)) ∘ₘ
      interiorAffineLaw μ r a q N B d hB y₀).real S -
    (Measure.pi (fun g => P.withDensity (fun w => ENNReal.ofReal (V g w)))).real S| ≤ _
  rw [← Measure.comp_assoc, Measure.deterministic_comp_eq_map (gather_measurable L), eG]
  refine HH.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
  calc
    _ ≤ ∑ _i : I, 2*(B:ℝ)*a*q^(d+1) := Finset.sum_le_sum (fun i _ => by
        have ec : ((Ag i).card:ℝ)≤B := by exact_mod_cast hc i
        gcongr)
    _ = (Fintype.card I:ℝ)*(2*(B:ℝ)*a*q^(d+1)) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast schedule_label_count N B D hB hDb) (by positivity)

end RarePhysicalFamilyApprox
