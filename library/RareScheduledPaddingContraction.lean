module

public import RareScheduledPaddingKernel
public import RareRawStationaryProjectionLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace RarePhysicalFamilyApprox
open RareAncillaryPadding RareGroupLikelihood RareRawRN RareRawPathLaw RareWordCoordinates
open RareBlockBudgets

theorem scheduled_padding_contract {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (X Y' : Measure (Fin N → Y))
    [IsProbabilityMeasure X] [IsProbabilityMeasure Y']
    (B D : ℕ) (hB : 0<B) (C : ℝ)
    (hC : ∀ S : Set (Fin N → Y), MeasurableSet S → |X.real S-Y'.real S|≤C)
    (S : Set (ScheduleG N B D → ℕ → Y)) (hS : MeasurableSet S) :
    |(scheduledPaddingKernel μ N B D hB ∘ₘ X).real S -
      (scheduledPaddingKernel μ N B D hB ∘ₘ Y').real S| ≤ C := by
  let L := selectedScheduleLayout N B D hB true
  let I := ScheduleG N B D
  let P := Measure.pi (fun _ : I => Measure.infinitePi (fun _ : ℕ => μ))
  let f (p : (Fin N → Y) × (I → ℕ → Y)) (i : I) := append (L.size i) (gather L p.1 i,p.2 i)
  have mf : Measurable f := Measurable.of_eval fun i => (append_measurable (L.size i)).comp
    ((((measurable_pi_apply i).comp (gather_measurable L)).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  have m (x : Measure (Fin N → Y)) [IsProbabilityMeasure x] :
      scheduledPaddingKernel μ N B D hB ∘ₘ x = (x.prod P).map f := by
    unfold scheduledPaddingKernel
    rw [← Measure.comp_assoc,Measure.deterministic_comp_eq_map (gather_measurable L)]
    unfold appendKernel
    let g (z : ((j : I) → Fin (L.size j) → Y) × (I → ℕ → Y)) (i : I) :=
      append (L.size i) (z.1 i,z.2 i)
    have mg : Measurable g := Measurable.of_eval fun i => (append_measurable (L.size i)).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
    change ((Kernel.id ×ₖ Kernel.const _ P).map g) ∘ₘ (x.map (gather L)) = _
    have : IsProbabilityMeasure (x.map (gather (Y:=Y) L)) :=
      (Measure.isProbabilityMeasure_map_iff (gather_measurable L).aemeasurable).2 inferInstance
    rw [← Measure.map_comp _ _ mg,← Measure.compProd_eq_comp_prod,Measure.compProd_const]
    have ep : (x.map (gather L)).prod P =
        (x.prod P).map (Prod.map (gather L) id) := by
      simpa only [Measure.map_id] using (Measure.map_prod_map x P (gather_measurable L)
        (measurable_id (α := I → ℕ → Y)))
    rw [ep,Measure.map_map mg ((gather_measurable L).prodMap measurable_id)]
    rfl
  rw [m X,m Y']
  exact RareMaskDensity.common_kernel_contract X Y' P f mf C hC S hS

theorem affine_interior_probability {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) {a q : ℝ} (ha : 0≤a) (hq : 0≤q) (hq1 : q≤1)
    (N B d : ℕ) (hB : 0<B) (hDB : 2*(d+1)≤B) (haB : (B:ℝ)*a≤1/2) (y₀ : Y) :
    IsProbabilityMeasure (interiorAffineLaw μ r a q N B d hB y₀) := by
  classical
  let D := d+1
  let L := selectedScheduleLayout N B D hB true
  let Ag := selectedScheduleStarts N B D hB true
  let V (g : ScheduleG N B D) (y : Fin (L.size g) → Y) :=
    if g.1=true then groupAffine r a q (L.size g) d (Ag g) y₀ y else 1
  have hd : 0<D := by dsimp [D]; omega
  let (g : ScheduleG N B D) : IsProbabilityMeasure
    ((Measure.pi (fun _ : Fin (L.size g) => μ)).withDensity (fun y => ENNReal.ofReal (V g y))) := by
    have iV : Integrable (V g) (Measure.pi (fun _ : Fin (L.size g) => μ)) ∧
        (∀ y, 0≤V g y) ∧ (∫ y,V g y ∂Measure.pi (fun _ : Fin (L.size g) => μ))=1 := by
      by_cases hg : g.1=true
      · have e := schedule_localAllowed_exact N B D hB hd hDB true g hg
        have ht : Ag g=localAllowed L (allScheduleStarts N B D) (scheduleGroup N B D) g := ite_eq_left hg
        have hfit (j : ℕ) (hj : j∈Ag g) : j+(d+1)≤L.size g := e.2.2 j (ht ▸ hj)
        have hc : ((Ag g).card:ℝ)≤B := by exact_mod_cast scheduleStarts_card N B D hB hd hDB true g hg
        have hs := (mul_le_mul_of_nonneg_right hc ha).trans haB
        have he := physical_group_linear_density_normalized μ r ir hr h1 ha hq hq1 (L.size g) d (Ag g) hfit y₀ hs
        have hV : V g = groupAffine r a q (L.size g) d (Ag g) y₀ := by simp [V,hg]
        rw [hV]
        exact ⟨he.2.1,fun y => (by norm_num : (0:ℝ)≤1/2).trans (he.1 y),he.2.2⟩
      · simp [V,hg]
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal iV.1 (ae_of_all _ iV.2.1),iV.2.2,ENNReal.ofReal_one]
  exact (Measure.isProbabilityMeasure_map_iff (flatten_measurable L).aemeasurable).2
    (inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun g => (Measure.pi
      (fun _ : Fin (L.size g) => μ)).withDensity (fun y => ENNReal.ofReal (V g y))))))

end RarePhysicalFamilyApprox
