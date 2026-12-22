module

public import RareScheduledStationaryProjection
public import RarePhysicalFamilyLayout

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace RarePhysicalFamilyApprox
open RareAncillaryPadding RareGroupLikelihood RareHellingerProduct
noncomputable section

def completeLabel {N B D : ℕ} (g : ScheduleG N B D) : Prop :=
  g.1 = true ∧ g.2.val < N/B

instance {N B D : ℕ} : DecidablePred (@completeLabel N B D) :=
  fun g => inferInstanceAs (Decidable (g.1 = true ∧ g.2.val < N/B))

def completeIndex (N B D : ℕ) : {g : ScheduleG N B D // completeLabel g} ≃ Fin (N/B) where
  toFun g := ⟨g.val.2.val,g.property.2⟩
  invFun j := ⟨ordinaryLabel N B D ⟨j.val,Nat.lt_succ_of_lt j.isLt⟩,rfl,j.isLt⟩
  left_inv g := Subtype.ext (Prod.ext g.property.1.symm (Fin.ext rfl))
  right_inv _j := Fin.ext rfl

theorem stationaryInteriorReadout_measurable {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (N B D : ℕ) (hB : 0<B) :
    Measurable (@stationaryInteriorReadout Y N B D hB) := by
  unfold stationaryInteriorReadout
  exact (flatten_measurable _).comp (Measurable.of_eval fun g =>
    ((observedPrefix_law μ _).measurable).comp (measurable_pi_apply g))

-- Bound normalization of dependent schedule factors.
set_option maxHeartbeats 900000 in
theorem stationary_schedule_factors {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ)
    (mr : Measurable r) (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    {a q : ℝ} (ha : 0≤a) (hq : 0<q) (hq1 : q<1) (N B d : ℕ)
    (hB : 0<B) (hD : d+1≤B) (haB : (B:ℝ)*a≤1/2) (y₀ : Y) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let C := P.withDensity (fun w => ENNReal.ofReal (stationaryAffine r a q (Finset.range (B-(d+1))) w))
    IsProbabilityMeasure C ∧
      stationaryInteriorLaw μ r a q N B (d+1) hB =
        Measure.pi (fun g : ScheduleG N B (d+1) => if completeLabel g then C else P) := by
  dsimp only
  have hfit : ∀ i∈Finset.range (B-(d+1)), i+(d+1)≤B := by
    intro i hi
    have := Finset.mem_range.mp hi
    omega
  have hs : ((Finset.range (B-(d+1))).card:ℝ)*a≤1/2 := by
    rw [Finset.card_range]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le B (d+1)) ha).trans haB
  have hf := padded_affine_factor μ r mr hr ir h1 ha hq hq1 B d
    (Finset.range (B-(d+1))) y₀ hfit hs
  dsimp only at hf
  refine ⟨⟨?_⟩,?_⟩
  · calc
      _ = ∫⁻ w, ENNReal.ofReal (stationaryAffine r a q (Finset.range (B-(d+1))) w)
        ∂Measure.infinitePi (fun _ : ℕ => μ) := by rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      _ = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal hf.2.2.2.2.1 (ae_of_all _ hf.2.2.2.2.2.1),
          hf.2.2.2.2.2.2.1,ENNReal.ofReal_one]
  · unfold stationaryInteriorLaw
    apply congrArg (fun f : ScheduleG N B (d+1) → Measure (ℕ → Y) => Measure.pi f)
    funext g
    by_cases hg : completeLabel g
    · rw [ite_eq_left hg]
      obtain ⟨ht,hk⟩ := hg
      let j : Fin (N/B+1) := ⟨g.2.val,Nat.lt_succ_of_lt hk⟩
      have hj : ordinaryLabel N B (d+1) j=g := Prod.ext ht.symm (Fin.ext rfl)
      rw [← hj, complete_interior_starts N B (d+1) hB hD j hk]
    · rw [ite_eq_right hg]
      by_cases ht : g.1 = true
      · rw [residual_interior_starts_empty N B (d+1) hB g ht
          (Nat.le_of_not_lt (fun hk => hg ⟨ht,hk⟩))]
        simp [stationaryAffine, show (fun _ : ℕ → Y => (1:ℝ≥0∞)) = 1 by rfl]
      · rw [selectedScheduleStarts, ite_eq_right ht]
        simp [stationaryAffine, show (fun _ : ℕ → Y => (1:ℝ≥0∞)) = 1 by rfl]

theorem exact_split_product {I E : Type*} [Fintype I] [MeasurableSpace E]
    (M P : Measure E) [IsProbabilityMeasure M] [IsProbabilityMeasure P]
    (p : I → Prop) [DecidablePred p] :
    (Measure.pi (fun i => if p i then M else P)).map
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => E) p) =
        (Measure.pi (fun _ : Subtype p => M)).prod
          (Measure.pi (fun _ : {i // ¬p i} => P)) := by
  classical
  let f : I → Measure E := fun i => if p i then M else P
  let (i : I) : IsProbabilityMeasure (f i) := by
    by_cases h : p i
    · simpa [f,h] using (inferInstance : IsProbabilityMeasure M)
    · simpa [f,h] using (inferInstance : IsProbabilityMeasure P)
  have h := (measurePreserving_piEquivPiSubtypeProd f p).map_eq
  have h₁ : (fun i : Subtype p => f i) = fun _ => M := by
    funext i
    simp [f,i.property]
  have h₂ : (fun i : {i // ¬p i} => f i) = fun _ => P := by
    funext i
    simp [f,i.property]
  rwa [h₁,h₂] at h

def scheduleTapeSplit (Y : Type*) [MeasurableSpace Y] (N B D : ℕ) :
    (ScheduleG N B D → ℕ → Y) ≃ᵐ
      ((Fin (N/B) → ℕ → Y) × ({i : ScheduleG N B D // ¬completeLabel i} → ℕ → Y)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ScheduleG N B D => ℕ → Y)
    (@completeLabel N B D)).trans
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin (N/B) => ℕ → Y)
        (completeIndex N B D)).prodCongr (MeasurableEquiv.refl _))

theorem stationaryScheduleSplit_exact {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ)
    (mr : Measurable r) (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    {a q : ℝ} (ha : 0≤a) (hq : 0<q) (hq1 : q<1) (N B d : ℕ)
    (hB : 0<B) (hD : d+1≤B) (haB : (B:ℝ)*a≤1/2) (y₀ : Y) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let C := P.withDensity (fun w => ENNReal.ofReal (stationaryAffine r a q (Finset.range (B-(d+1))) w))
    MeasurePreserving (scheduleTapeSplit Y N B (d+1))
      (stationaryInteriorLaw μ r a q N B (d+1) hB)
      ((Measure.pi (fun _ : Fin (N/B) => C)).prod
       (Measure.pi (fun _ : {i : ScheduleG N B (d+1) // ¬completeLabel i} => P))) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let C := P.withDensity (fun w => ENNReal.ofReal (stationaryAffine r a q (Finset.range (B-(d+1))) w))
  obtain ⟨hC,hL⟩ := stationary_schedule_factors μ r mr hr ir h1 ha hq hq1 N B d hB hD haB y₀
  let := hC
  have hsplit : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ScheduleG N B (d+1) => ℕ → Y)
          (@completeLabel N B (d+1)))
      (stationaryInteriorLaw μ r a q N B (d+1) hB)
      ((Measure.pi (fun _ : {i : ScheduleG N B (d+1) // completeLabel i} => C)).prod
       (Measure.pi (fun _ : {i : ScheduleG N B (d+1) // ¬completeLabel i} => P))) := by
    constructor
    · exact (MeasurableEquiv.piEquivPiSubtypeProd _ _).measurable
    · rw [hL]
      exact exact_split_product C P _
  have hre := measurePreserving_piCongrLeft (fun _ : Fin (N/B) => C) (completeIndex N B (d+1))
  exact (hre.prod (MeasurePreserving.id _)).comp hsplit

end
end RarePhysicalFamilyApprox
