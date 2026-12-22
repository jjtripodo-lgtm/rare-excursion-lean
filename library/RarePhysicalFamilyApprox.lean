module

public import RareShiftedGroup
public import RareRawProductStrip
public import RarePhysicalGroupNormalize
public import RarePhysicalGroupAggregate

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators

namespace RarePhysicalFamilyApprox
open RareGroupedSource RareMaskDensity RareGroupLikelihood RareRawProductStrip RareHellingerProduct

theorem normalized_product_event {G : Type*} [Fintype G]
    {E : G → Type*} [∀ g, MeasurableSpace (E g)]
    (μ : ∀ g, Measure (E g)) [∀ g, IsProbabilityMeasure (μ g)]
    (u v : ∀ g, E g → ℝ)
    (iu : ∀ g, Integrable (u g) (μ g)) (iv : ∀ g, Integrable (v g) (μ g))
    (hu : ∀ g x, 0≤u g x) (hv : ∀ g x, 0≤v g x)
    (hU : ∀ g, (∫ x, u g x ∂μ g)=1) (hV : ∀ g, (∫ x, v g x ∂μ g)=1)
    (S : Set (∀ g, E g)) (mS : MeasurableSet S) :
    |(Measure.pi (fun g => (μ g).withDensity (fun x => ENNReal.ofReal (u g x)))).real S -
      (Measure.pi (fun g => (μ g).withDensity (fun x => ENNReal.ofReal (v g x)))).real S| ≤
      2*Real.sqrt (∑ g, cost (μ g) (u g) (v g)) := by
  rw [pi_withDensity_joint μ u iu hu hU, pi_withDensity_joint μ v iv hv hV]
  exact (event_diff_le_sqrt_cost (Measure.pi μ) (joint u) (joint v)
    (joint_integrable μ u iu) (joint_integrable μ v iv) (joint_nonneg u hu) (joint_nonneg v hv)
    (joint_unit μ u hU) (joint_unit μ v hV) S mS).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (joint_cost_le μ u v iu iv hu hv hU hV)) (by norm_num))

def fiberRead {T G Y : Type*} (ι : T → G) (y : ∀ g, {i : T // ι i=g} → Y) (i : T) : Y :=
  y (ι i) ⟨i,rfl⟩

theorem fiberRead_measurable {T G Y : Type*} [MeasurableSpace Y] (ι : T → G) :
    Measurable (fiberRead (Y:=Y) ι) := Measurable.of_eval (fun i =>
      (measurable_pi_apply (⟨i,rfl⟩ : {j : T // ι j=ι i})).comp (measurable_pi_apply (ι i)))

theorem fiberRead_fiberProj {T G Y : Type*} (ι : T → G) :
    fiberRead (Y:=Y) ι ∘ fiberProj ι = id := rfl

/-- A product-law comparison in spatial fibers gives the same bound on
events of the original (unlabelled, unnested) observation word. -/
theorem actual_readout_event {T G Y : Type*} [Fintype G] [MeasurableSpace Y]
    (ι : T → G) (P : Measure (T → Y))
    (μ : ∀ g, Measure ({i : T // ι i=g} → Y)) [∀ g, IsProbabilityMeasure (μ g)]
    (u v : ∀ g, ({i : T // ι i=g} → Y) → ℝ)
    (iu : ∀ g, Integrable (u g) (μ g)) (iv : ∀ g, Integrable (v g) (μ g))
    (hu : ∀ g x, 0≤u g x) (hv : ∀ g x, 0≤v g x)
    (hU : ∀ g, (∫ x, u g x ∂μ g)=1) (hV : ∀ g, (∫ x, v g x ∂μ g)=1)
    (hP : P.map (fiberProj ι) =
      Measure.pi (fun g => (μ g).withDensity (fun x => ENNReal.ofReal (u g x))))
    (S : Set (T → Y)) (mS : MeasurableSet S) :
    |P.real S -
      ((Measure.pi (fun g => (μ g).withDensity (fun x => ENNReal.ofReal (v g x)))).map (fiberRead ι)).real S| ≤
      2*Real.sqrt (∑ g, cost (μ g) (u g) (v g)) := by
  have H : (P.map (fiberProj ι)).map (fiberRead ι) = P := by
    rw [Measure.map_map (fiberRead_measurable ι) (fiberProj_measurable ι),
      fiberRead_fiberProj,Measure.map_id]
  have mT := mS.preimage (fiberRead_measurable ι)
  rw [← H,hP,map_measureReal_apply (fiberRead_measurable ι) mS,
    map_measureReal_apply (fiberRead_measurable ι) mS]
  exact normalized_product_event μ u v iu iv hu hv hU hV _ mT
end RarePhysicalFamilyApprox


namespace RarePhysicalFamilyApprox
open RareGroupedSource RareMaskDensity RareGroupLikelihood RareGroupEnvelope RareActualCappedVisit
  RareShiftedGroup RareRawProductStrip RareHellingerProduct

structure Layout {G : Type*} {N : ℕ} (obsGrp : Fin N → G) where
  size : G → ℕ
  start : G → ℕ
  inside : ∀ g, start g+size g≤N
  enum : ∀ g, Fin (size g) ≃ {i : Fin N // obsGrp i=g}
  index : ∀ g j, ((enum g j).1 : ℕ) = start g+j.val

def gather {G Y : Type*} {N : ℕ} {obsGrp : Fin N → G} (L : Layout obsGrp)
    (y : Fin N → Y) (g : G) (j : Fin (L.size g)) : Y := y (L.enum g j).1

def flatten {G Y : Type*} {N : ℕ} {obsGrp : Fin N → G} (L : Layout obsGrp)
    (y : ∀ g, Fin (L.size g) → Y) (i : Fin N) : Y :=
  y (obsGrp i) ((L.enum (obsGrp i)).symm ⟨i,rfl⟩)

theorem gather_measurable {G Y : Type*} {N : ℕ} {obsGrp : Fin N → G} (L : Layout obsGrp)
    [MeasurableSpace Y] : Measurable (gather (Y:=Y) L) :=
  Measurable.of_eval (fun g => Measurable.of_eval (fun j => measurable_pi_apply (L.enum g j).1))

theorem flatten_measurable {G Y : Type*} {N : ℕ} {obsGrp : Fin N → G} (L : Layout obsGrp)
    [MeasurableSpace Y] : Measurable (flatten (Y:=Y) L) :=
  Measurable.of_eval (fun i => (measurable_pi_apply ((L.enum (obsGrp i)).symm ⟨i,rfl⟩)).comp
    (measurable_pi_apply (obsGrp i)))

theorem flatten_gather {G Y : Type*} {N : ℕ} {obsGrp : Fin N → G} (L : Layout obsGrp) :
    flatten (Y:=Y) L ∘ gather L = id := by
  funext x i
  change x ((L.enum (obsGrp i)) ((L.enum (obsGrp i)).symm ⟨i,rfl⟩)).1 = x i
  simp

noncomputable def groupTrue {Y : Type*} (r : Y → ℝ) (a q : ℝ) (n d : ℕ)
    (A : Finset ℕ) (y₀ : Y) (y : Fin n → Y) : ℝ :=
  ∑ S ∈ A.powerset, component (canonicalWeight q d) (fun j : Fin (d+1) => (j:ℕ)+1)
    r a A S (extendWord y₀ n y)

noncomputable def groupAffine {Y : Type*} (r : Y → ℝ) (a q : ℝ) (n d : ℕ)
    (A : Finset ℕ) (y₀ : Y) (y : Fin n → Y) : ℝ :=
  1+∑ i ∈ A, a*(single (canonicalWeight q d) (fun j : Fin (d+1) => (j:ℕ)+1)
    r i (extendWord y₀ n y)-1)

theorem groupTrue_measurable {Y : Type*} [MeasurableSpace Y] (r : Y → ℝ)
    (mr : Measurable r) (a q : ℝ) (n d : ℕ) (A : Finset ℕ) (y₀ : Y) :
    Measurable (groupTrue r a q n d A y₀) := by
  have mExt : Measurable (extendWord y₀ n) := Measurable.of_eval fun k => by
    by_cases hk : k<n
    · simpa [extendWord,hk] using (measurable_pi_apply (⟨k,hk⟩ : Fin n) :
        Measurable (fun y : Fin n → Y => y ⟨k,hk⟩))
    · simp [extendWord,hk,measurable_const]
  exact Finset.measurable_sum _ (fun S _ =>
    (RareGroupComponentLp.measurable_component _ _ _ mr _ _ _).comp mExt)

theorem groupTrue_nonneg {Y : Type*} (r : Y → ℝ) (hr : ∀ y, 0≤r y)
    (a q : ℝ) (ha : 0≤a) (ha1 : a≤1) (hq : 0≤q) (hq1 : q≤1)
    (n d : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.range n) (y₀ : Y) (y : Fin n → Y) :
    0≤groupTrue r a q n d A y₀ y := by
  refine Finset.sum_nonneg (fun S hS => ?_)
  exact (component_le _ (canonicalWeight_nonneg hq hq1 d) _ r hr ha ha1 A S n
    ((Finset.mem_powerset.mp hS).trans hA) (extendWord y₀ n y)).1

theorem normalized_from_withDensity {E : Type*} [MeasurableSpace E]
    (μ P : Measure E) [IsProbabilityMeasure P]
    (u : E → ℝ) (mU : Measurable u) (hu : ∀ x, 0≤u x)
    (hP : P = μ.withDensity (fun x => ENNReal.ofReal (u x))) :
    Integrable u μ ∧ (∫ x, u x ∂μ)=1 := by
  have h : (∫⁻ x, ENNReal.ofReal (u x) ∂μ) = 1 := by
    have h := congrArg (fun η => η Set.univ) hP
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.symm
  have hi : Integrable u μ := ⟨mU.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).2 (by
    simp_rw [Real.norm_of_nonneg (hu _)]
    rw [h]; exact ENNReal.one_lt_top)⟩
  refine ⟨hi,?_⟩
  have H := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hu)
  rw [h] at H
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hu), ENNReal.toReal_one] using
    congrArg ENNReal.toReal H

/-- Product of genuine physical strip or interior laws, on renumbered local
observational windows. Outside the selected family the factor is exactly
background, not an approximating law. -/
theorem actual_family_density_product {Ω G Y : Type*} [MeasurableSpace Ω]
    [Fintype G] [DecidableEq G] [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (d N : ℕ) (coin : Key → Ω → Bool) (mc : ∀ k, Measurable (coin k))
    (hi : iIndepFun coin ρ) (a q : ℝ) (ha : 0≤a) (ha1 : a≤1) (hq : 0≤q) (hq1 : q≤1)
    (hA : ∀ j, ρ (coin (j,(false,0)) ⁻¹' {true}) = ENNReal.ofReal a)
    (hQ : ∀ k j, ρ (coin (k+j,(true,k)) ⁻¹' {true}) = ENNReal.ofReal q)
    (A : Finset ℕ) (grp : ℕ → G) (pick : G → Bool) (b : Bool)
    (obsGrp : Fin N → G) (L : Layout obsGrp) (Ag : G → Finset ℕ) (y₀ : Y)
    (hfit : ∀ g w i, pick g=b →
      physicalMask d coin (subsetGroup A grp g) N w i=true → obsGrp i=g)
    (hgeo : ∀ g, pick g=b → subsetGroup A grp g = (Ag g).map (offEmb (L.start g)))
    (hrng : ∀ g, Ag g ⊆ Finset.range (L.size g))
    (hend : ∀ g j, j∈Ag g → j+(d+1)≤L.size g) :
    (rendered μ ν ρ (partMask d N coin A grp pick b)).map (gather L) =
      Measure.pi (fun g => (Measure.pi (fun _ : Fin (L.size g) => μ)).withDensity
        (fun y => ENNReal.ofReal (if pick g=b then groupTrue r a q (L.size g) d (Ag g) y₀ y else 1))) := by
  classical
  let F (g : G) := {i : Fin N // obsGrp i=g}
  let P := rendered μ ν ρ (partMask d N coin A grp pick b)
  let X (g : G) := physicalMask d coin (subsetGroup A grp g) N
  let E (g : G) := ((ρ.map (X g)).prod (Measure.pi (fun _ : F g => μ.prod ν))).map
    (fun z i => letter (if pick g=b then z.1 i.1 else false) (z.2 i))
  let β (g : G) (y : F g → Y) (i : Fin (L.size g)) := y (L.enum g i)
  have mβ (g : G) : Measurable (β g) := Measurable.of_eval (fun j => measurable_pi_apply (L.enum g j))
  have hEprob (g : G) : IsProbabilityMeasure (E g) := by unfold E; infer_instance
  have hβprob (g : G) : IsProbabilityMeasure ((E g).map (β g)) := inferInstance
  have Pprod : P.map (fiberProj obsGrp) = Measure.pi E :=
    physical_family_product μ ν ρ d N coin mc hi A grp pick b obsGrp hfit
  have mB : Measurable (fun (y : ∀ g, F g → Y) g => β g (y g)) :=
    Measurable.of_eval (fun g => (mβ g).comp (measurable_pi_apply g))
  change P.map ((fun (y : ∀ g, F g → Y) g => β g (y g)) ∘ fiberProj obsGrp) = _
  rw [← Measure.map_map mB (fiberProj_measurable obsGrp), Pprod,
    Measure.pi_map_pi (fun g => (mβ g).aemeasurable)]
  congr 1
  funext g
  by_cases hg : pick g=b
  · have hm (g : G) : Measurable (X g) := physicalMask_measurable d coin mc _ N
    have hE : E g = (rendered μ ν ρ (X g)).map (fun y (i : F g) => y i.1) := by
      rw [physical_local_marginal μ ν ρ N obsGrp g (X g) (hm g)]
      simp only [E,ite_eq_left hg]
      rfl
    rw [hE, Measure.map_map (mβ g) (Measurable.of_eval (fun i : F g => measurable_pi_apply i.1))]
    have ht : (β g ∘ (fun y : Fin N → Y => fun (i : F g) => y i.1)) =
        (fun y i => y ⟨L.start g+i,by have := L.inside g; have := i.isLt; omega⟩) := by
      funext y i
      apply congrArg y
      exact Fin.ext (L.index g i)
    rw [ht,show X g = physicalMask d coin ((Ag g).map (offEmb (L.start g))) N by rw [← hgeo g hg]]
    simpa only [ite_eq_left hg,groupTrue] using
      shifted_group_component_rn μ ν r mr ir hr h1 hν ρ coin mc hi a q ha ha1 hq hA hQ
        (L.start g) (L.size g) N d (L.inside g) (canonicalWeight q d)
        (canonicalWeight_nonneg hq hq1 d) (canonicalWeight_sum q d) (fun _ => rfl)
        (Ag g) (hrng g) (hend g) y₀
  · let M := Measure.pi (fun _ : F g => μ.prod ν)
    have hE : E g = M.map (fun z i => letter false (z i)) := by
      change (((ρ.map (X g)).prod M).map fun z i =>
        letter (if pick g=b then z.1 i.1 else false) (z.2 i)) = _
      simp only [ite_eq_right hg]
      change (((ρ.map (X g)).prod M).map ((fun z i => letter false (z i)) ∘ Prod.snd)) = _
      have ml : Measurable (fun (z : F g → Y×Y) i => letter false (z i)) :=
        Measurable.of_eval (fun i => (letter_measurable false).comp (measurable_pi_apply i))
      rw [← Measure.map_map ml measurable_snd,
        Measure.map_snd_prod,measure_univ,one_smul]
    rw [hE]
    have hM : M.map (fun z i => letter false (z i)) = Measure.pi (fun _ : F g => μ) := by
      have hprob (i : F g) : IsProbabilityMeasure ((μ.prod ν).map (letter false)) := inferInstance
      unfold M
      rw [Measure.pi_map_pi (f:=fun _ : F g => letter false)
        (fun _ => (letter_measurable false).aemeasurable)]
      simp_rw [letter_map]
      rfl
    rw [hM]
    have h := (measurePreserving_piCongrLeft (fun _ : F g => μ) (L.enum g)).symm
      (MeasurableEquiv.piCongrLeft (fun _ : F g => Y) (L.enum g))
    have hf : (Measure.pi (fun _ : F g => μ)).map (β g) = Measure.pi (fun _ : Fin (L.size g) => μ) :=
      h.map_eq
    rw [hf]
    simp only [ite_eq_right hg,ENNReal.ofReal_one]
    rw [show (fun _ : Fin (L.size g) → Y => (1:ℝ≥0∞)) = 1 from rfl,withDensity_one]

end RarePhysicalFamilyApprox

namespace RarePhysicalFamilyApprox
open RareGroupedSource RareMaskDensity RareGroupLikelihood RareGroupEnvelope RareActualCappedVisit
  RareShiftedGroup RareRawProductStrip RareHellingerProduct

/-- Direct actual-event comparison with a normalized independent affine
density product. The bound uses the sum of the physical block Hellinger
costs; absent groups contribute zero. -/
theorem actual_family_affine_event_bound {Ω G Y : Type*} [MeasurableSpace Ω]
    [Fintype G] [DecidableEq G] [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (d N : ℕ) (coin : Key → Ω → Bool) (mc : ∀ k, Measurable (coin k))
    (hi : iIndepFun coin ρ) (a q : ℝ) (ha : 0≤a) (ha1 : a≤1) (hq : 0≤q) (hq1 : q≤1)
    (hA : ∀ j, ρ (coin (j,(false,0)) ⁻¹' {true}) = ENNReal.ofReal a)
    (hQ : ∀ k j, ρ (coin (k+j,(true,k)) ⁻¹' {true}) = ENNReal.ofReal q)
    (A : Finset ℕ) (grp : ℕ → G) (pick : G → Bool) (b : Bool)
    (obsGrp : Fin N → G) (L : Layout obsGrp) (Ag : G → Finset ℕ) (y₀ : Y)
    (hfit : ∀ g w i, pick g=b →
      physicalMask d coin (subsetGroup A grp g) N w i=true → obsGrp i=g)
    (hgeo : ∀ g, pick g=b → subsetGroup A grp g = (Ag g).map (offEmb (L.start g)))
    (hrng : ∀ g, Ag g ⊆ Finset.range (L.size g))
    (hend : ∀ g j, j∈Ag g → j+(d+1)≤L.size g)
    (hsmall : ∀ g, pick g=b → ((Ag g).card:ℝ)*a≤1/2)
    (S : Set (Fin N → Y)) (mS : MeasurableSet S) :
    |(rendered μ ν ρ (partMask d N coin A grp pick b)).real S -
      ((Measure.pi (fun g => (Measure.pi (fun _ : Fin (L.size g) => μ)).withDensity
        (fun y => ENNReal.ofReal (if pick g=b then groupAffine r a q (L.size g) d (Ag g) y₀ y else 1)))).map
        (flatten L)).real S| ≤
      2*Real.sqrt (∑ g, if pick g=b then
        (physicalGroupCost μ r a q (L.size g) d (Ag g) y₀).toReal else 0) := by
  classical
  let M (g : G) := Measure.pi (fun _ : Fin (L.size g) => μ)
  let u (g : G) (y : Fin (L.size g) → Y) :=
    if pick g=b then groupTrue r a q (L.size g) d (Ag g) y₀ y else 1
  let v (g : G) (y : Fin (L.size g) → Y) :=
    if pick g=b then groupAffine r a q (L.size g) d (Ag g) y₀ y else 1
  let P := rendered μ ν ρ (partMask d N coin A grp pick b)
  have hP : P.map (gather L) = Measure.pi (fun g => (M g).withDensity (fun y => ENNReal.ofReal (u g y))) :=
    actual_family_density_product μ ν ρ r mr ir hr h1 hν d N coin mc hi a q ha ha1 hq hq1 hA hQ
      A grp pick b obsGrp L Ag y₀ hfit hgeo hrng hend
  have hu (g : G) (y : Fin (L.size g) → Y) : 0≤u g y := by
    by_cases hg : pick g=b
    · simpa only [u,ite_eq_left hg] using groupTrue_nonneg r hr a q ha ha1 hq hq1 (L.size g) d
        (Ag g) (hrng g) y₀ y
    · simp [u,hg]
  have hU (g : G) : Integrable (u g) (M g) ∧ (∫ y, u g y ∂M g)=1 := by
    by_cases hg : pick g=b
    · let Pg := rendered μ ν ρ (physicalMask d coin (Ag g) (L.size g))
      let hPg : IsProbabilityMeasure Pg := by unfold Pg rendered; infer_instance
      have hPg' : Pg = (M g).withDensity (fun y => ENNReal.ofReal (u g y)) := by
        simpa only [u,ite_eq_left hg,groupTrue] using
          physical_group_component_rn μ ν r mr ir hr h1 hν ρ coin mc hi a q ha ha1 hq hA hQ
            (L.size g) d (canonicalWeight q d) (canonicalWeight_nonneg hq hq1 d)
            (canonicalWeight_sum q d) (fun _ => rfl) (Ag g) (hrng g) (hend g) y₀
      have mU : Measurable (u g) := by
        simpa only [u,ite_eq_left hg] using groupTrue_measurable r mr a q (L.size g) d (Ag g) y₀
      exact normalized_from_withDensity (M g) Pg (u g) mU (hu g) hPg'
    · simp [u,hg]
  have hV (g : G) : (∀ y, 0≤v g y) ∧ Integrable (v g) (M g) ∧ (∫ y, v g y ∂M g)=1 := by
    by_cases hg : pick g=b
    · have h := physical_group_linear_density_normalized μ r ir hr h1 ha hq hq1
        (L.size g) d (Ag g) (hend g) y₀ (hsmall g hg)
      refine ⟨fun y => ?_, ?_⟩
      · have hL := (by norm_num : (0:ℝ)≤1/2).trans (h.1 y)
        simpa only [v,ite_eq_left hg,groupAffine] using hL
      · simpa only [v,ite_eq_left hg,groupAffine] using h.2
    · simp [v,hg]
  have hcost (g : G) : cost (M g) (u g) (v g) = if pick g=b then
      (physicalGroupCost μ r a q (L.size g) d (Ag g) y₀).toReal else 0 := by
    by_cases hg : pick g=b
    · have hc := (cost_affinity (M g) (u g) (v g) (hU g).1 (hV g).2.1 (hu g) (hV g).1).1
      have he := ofReal_integral_eq_lintegral_ofReal hc
        (ae_of_all _ (fun y => sq_nonneg (√(u g y) - √(v g y))))
      have hn : 0 ≤ (∫ (x : Fin (L.size g) → Y), RareStripHellinger.sqH (u g x) (v g x) ∂M g) :=
        cost_nonneg (M g) (u g) (v g)
      have hf := congrArg ENNReal.toReal he
      rw [ENNReal.toReal_ofReal hn] at hf
      unfold cost
      rw [hf]
      simp only [u,v,ite_eq_left hg,physicalGroupCost,groupTrue,groupAffine,M]
    · simp [cost,RareStripHellinger.sqH,u,v,hg]
  have hh : (P.map (gather L)).map (flatten L) = P := by
    rw [Measure.map_map (flatten_measurable L) (gather_measurable L),flatten_gather,Measure.map_id]
  change |P.real S - ((Measure.pi (fun g => (M g).withDensity
    (fun y => ENNReal.ofReal (v g y)))).map (flatten L)).real S| ≤ _
  rw [← hh,hP,map_measureReal_apply (flatten_measurable L) mS,
    map_measureReal_apply (flatten_measurable L) mS]
  have H := normalized_product_event M u v (fun g => (hU g).1) (fun g => (hV g).2.1)
    hu (fun g => (hV g).1) (fun g => (hU g).2) (fun g => (hV g).2.2)
    ((flatten L) ⁻¹' S) (mS.preimage (flatten_measurable L))
  simpa only [hcost] using H

end RarePhysicalFamilyApprox

namespace RarePhysicalFamilyApprox
open RareGroupedSource RareMaskDensity RareGroupLikelihood RareGroupEnvelope RareActualCappedVisit
  RareShiftedGroup RareRawProductStrip RareHellingerProduct RareRawPathLaw RareRawRN RareWordCoordinates

/-- End-to-end finite observation comparison. The original stationary
hidden-chain word is compared with the normalized capped affine product.
Strip error is the genuine unlabelled strip-only law discrepancy. -/
theorem stationary_affine_event_bound {Ω G Y : Type*} [MeasurableSpace Ω]
    [Fintype G] [DecidableEq G] [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (d N : ℕ) (coin : Key → Ω → Bool) (mc : ∀ k, Measurable (coin k))
    (hi : iIndepFun coin ρ) (a q : ℝ) (ha : 0≤a) (ha1 : a≤1) (hq : 0≤q) (hq1 : q≤1)
    (hqs : q<1)
    (hm : ∀ k z, ρ (coin k ⁻¹' {z}) = transition a q k.2.1 z)
    (omitStarts : Finset ℕ) (grp : ℕ → G) (pick : G → Bool)
    (cut : Finset ℕ) (hcut : ∀ j, grp j ≠ grp (j+1) → j+1 ∈ cut) (C : ℝ)
    (hstrip : ∀ T : Set (Fin N → Y), MeasurableSet T →
      |(rendered μ ν ρ (partMask d N coin ((Finset.range N) \ omitStarts) grp pick false)).real T -
        (rendered μ ν ρ (fun _ (_ : Fin N) => false)).real T| ≤ C)
    (obsGrp : Fin N → G) (L : Layout obsGrp) (Ag : G → Finset ℕ) (y₀ : Y)
    (hfit : ∀ g w i, pick g=true →
      physicalMask d coin (subsetGroup ((Finset.range N) \ omitStarts) grp g) N w i=true → obsGrp i=g)
    (hgeo : ∀ g, pick g=true → subsetGroup ((Finset.range N) \ omitStarts) grp g = (Ag g).map (offEmb (L.start g)))
    (hrng : ∀ g, Ag g ⊆ Finset.range (L.size g))
    (hend : ∀ g j, j∈Ag g → j+(d+1)≤L.size g)
    (hsmall : ∀ g, pick g=true → ((Ag g).card:ℝ)*a≤1/2)
    (S : Set (Fin N → Y)) (mS : MeasurableSet S) :
    |((observedWord (transition a q) μ ν (stationary a q) N).map (wordEquiv N)).real S -
      ((Measure.pi (fun g => (Measure.pi (fun _ : Fin (L.size g) => μ)).withDensity
        (fun y => ENNReal.ofReal (if pick g=true then groupAffine r a q (L.size g) d (Ag g) y₀ y else 1)))).map
        (flatten L)).real S| ≤
      a/(1-q+a) + (N:ℝ)*a*q^(d+1) + (cut.card:ℝ)*((d+1:ℕ):ℝ)^2*a^2 +
      (omitStarts.card:ℝ)*a + C +
        2*Real.sqrt (∑ g, if pick g=true then
          (physicalGroupCost μ r a q (L.size g) d (Ag g) y₀).toReal else 0) := by
  have h1' := stationary_strips_to_interiors μ ν ρ d N coin mc hi ha ha1 hq hqs hm
    omitStarts grp pick cut hcut C hstrip S mS
  have hA (j : ℕ) : ρ (coin (j,(false,0)) ⁻¹' {true}) = ENNReal.ofReal a :=
    hm (j,(false,0)) true
  have hQ (k j : ℕ) : ρ (coin (k+j,(true,k)) ⁻¹' {true}) = ENNReal.ofReal q :=
    hm (k+j,(true,k)) true
  have h2 := actual_family_affine_event_bound μ ν ρ r mr ir hr h1 hν d N coin mc hi a q ha ha1 hq hq1 hA hQ
    ((Finset.range N) \ omitStarts) grp pick true obsGrp L Ag y₀ hfit hgeo hrng hend hsmall S mS
  exact (abs_sub_le _ _ _).trans (add_le_add h1' h2)

end RarePhysicalFamilyApprox

namespace RarePhysicalFamilyApprox
open RareGroupedSource RareMaskDensity RareGroupLikelihood RareGroupEnvelope RareActualCappedVisit
  RareShiftedGroup RareRawProductStrip RareHellingerProduct

theorem null_gather {G Y : Type*} [Fintype G] [DecidableEq G] [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] {N : ℕ} {obsGrp : Fin N → G}
    (L : Layout obsGrp) :
    (Measure.pi (fun _ : Fin N => μ)).map (gather L) =
      Measure.pi (fun g => Measure.pi (fun _ : Fin (L.size g) => μ)) := by
  let β (g : G) (y : {i : Fin N // obsGrp i=g} → Y) (i : Fin (L.size g)) := y (L.enum g i)
  have mb (g : G) : Measurable (β g) := Measurable.of_eval (fun i => measurable_pi_apply (L.enum g i))
  change (Measure.pi (fun _ : Fin N => μ)).map ((fun (y : ∀ g, {i : Fin N // obsGrp i=g} → Y) g =>
    β g (y g)) ∘ fiberProj obsGrp) = _
  have mB : Measurable (fun (y : ∀ g, {i : Fin N // obsGrp i=g} → Y) g => β g (y g)) :=
    Measurable.of_eval (fun g => (mb g).comp (measurable_pi_apply g))
  have hp : (Measure.pi (fun _ : Fin N => μ)).map (fiberProj obsGrp) =
    Measure.pi (fun g => Measure.pi (fun _ : {i : Fin N // obsGrp i=g} => μ)) := pi_fibers obsGrp μ
  rw [← Measure.map_map mB (fiberProj_measurable obsGrp), hp]
  rw [Measure.pi_map_pi (f:=β) (fun g => (mb g).aemeasurable)]
  congr 1
  funext g
  exact ((measurePreserving_piCongrLeft (fun _ : {i : Fin N // obsGrp i=g} => μ)
    (L.enum g)).symm (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin N // obsGrp i=g} => Y)
      (L.enum g))).map_eq

theorem normalized_affine_to_background {G Y : Type*} [Fintype G] [DecidableEq G] [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] {N : ℕ} {obsGrp : Fin N → G}
    (L : Layout obsGrp) (v : ∀ g, (Fin (L.size g) → Y) → ℝ)
    (iv : ∀ g, Integrable (v g) (Measure.pi (fun _ : Fin (L.size g) => μ)))
    (hv : ∀ g x, 0≤v g x)
    (hv1 : ∀ g, (∫ x, v g x ∂Measure.pi (fun _ : Fin (L.size g) => μ))=1)
    (S : Set (Fin N → Y)) (mS : MeasurableSet S) :
    |((Measure.pi (fun g => (Measure.pi (fun _ : Fin (L.size g) => μ)).withDensity
      (fun y => ENNReal.ofReal (v g y)))).map (flatten L)).real S -
      (Measure.pi (fun _ : Fin N => μ)).real S| ≤
      2*Real.sqrt (∑ g, cost (Measure.pi (fun _ : Fin (L.size g) => μ)) (v g) (fun _ => 1)) := by
  let M (g : G) := Measure.pi (fun _ : Fin (L.size g) => μ)
  have hg := null_gather μ L
  have hh : (Measure.pi M).map (flatten L) = Measure.pi (fun _ : Fin N => μ) := by
    rw [← hg, Measure.map_map (flatten_measurable L) (gather_measurable L), flatten_gather, Measure.map_id]
  rw [← hh, map_measureReal_apply (flatten_measurable L) mS, map_measureReal_apply (flatten_measurable L) mS]
  have h := normalized_product_event M v (fun _ _ => 1) iv (fun _ => integrable_const 1)
    hv (by intros; positivity) hv1 (by intro; simp) ((flatten L) ⁻¹' S)
    (mS.preimage (flatten_measurable L))
  simpa only [ENNReal.ofReal_one,show ∀ g, (fun _ : Fin (L.size g) → Y => (1:ℝ≥0∞)) = 1 from fun _ => rfl,
    withDensity_one] using h

/-- A selected physical family (in particular, strips alone) compared
directly to the actual background word. The two sums are respectively
the true→affine and affine→background costs, so only the second requires
a separate per-group strip envelope. -/
theorem actual_family_background_event_bound {Ω G Y : Type*} [MeasurableSpace Ω]
    [Fintype G] [DecidableEq G] [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (d N : ℕ) (coin : Key → Ω → Bool) (mc : ∀ k, Measurable (coin k))
    (hi : iIndepFun coin ρ) (a q : ℝ) (ha : 0≤a) (ha1 : a≤1) (hq : 0≤q) (hq1 : q≤1)
    (hA : ∀ j, ρ (coin (j,(false,0)) ⁻¹' {true}) = ENNReal.ofReal a)
    (hQ : ∀ k j, ρ (coin (k+j,(true,k)) ⁻¹' {true}) = ENNReal.ofReal q)
    (A : Finset ℕ) (grp : ℕ → G) (pick : G → Bool) (b : Bool)
    (obsGrp : Fin N → G) (L : Layout obsGrp) (Ag : G → Finset ℕ) (y₀ : Y)
    (hfit : ∀ g w i, pick g=b →
      physicalMask d coin (subsetGroup A grp g) N w i=true → obsGrp i=g)
    (hgeo : ∀ g, pick g=b → subsetGroup A grp g = (Ag g).map (offEmb (L.start g)))
    (hrng : ∀ g, Ag g ⊆ Finset.range (L.size g))
    (hend : ∀ g j, j∈Ag g → j+(d+1)≤L.size g)
    (hsmall : ∀ g, pick g=b → ((Ag g).card:ℝ)*a≤1/2)
    (S : Set (Fin N → Y)) (mS : MeasurableSet S) :
    |(rendered μ ν ρ (partMask d N coin A grp pick b)).real S -
      (Measure.pi (fun _ : Fin N => μ)).real S| ≤
      2*Real.sqrt (∑ g, if pick g=b then
        (physicalGroupCost μ r a q (L.size g) d (Ag g) y₀).toReal else 0) +
      2*Real.sqrt (∑ g, if pick g=b then
        cost (Measure.pi (fun _ : Fin (L.size g) => μ)) (groupAffine r a q (L.size g) d (Ag g) y₀)
          (fun _ => 1) else 0) := by
  classical
  let M (g : G) := Measure.pi (fun _ : Fin (L.size g) => μ)
  let v (g : G) (y : Fin (L.size g) → Y) :=
    if pick g=b then groupAffine r a q (L.size g) d (Ag g) y₀ y else 1
  have hV (g : G) : (∀ y, 0≤v g y) ∧ Integrable (v g) (M g) ∧ (∫ y, v g y ∂M g)=1 := by
    by_cases hg : pick g=b
    · have h := physical_group_linear_density_normalized μ r ir hr h1 ha hq hq1
        (L.size g) d (Ag g) (hend g) y₀ (hsmall g hg)
      refine ⟨fun y => ?_, ?_⟩
      · have hL := (by norm_num : (0:ℝ)≤1/2).trans (h.1 y)
        simpa only [v,ite_eq_left hg,groupAffine] using hL
      · simpa only [v,ite_eq_left hg,groupAffine] using h.2
    · simp [v,hg]
  have hCost (g : G) : cost (M g) (v g) (fun _ => 1) = if pick g=b then
    cost (M g) (groupAffine r a q (L.size g) d (Ag g) y₀) (fun _ => 1) else 0 := by
    by_cases hg : pick g=b
    · simp only [v,ite_eq_left hg]
    · simp [v,hg,cost,RareStripHellinger.sqH]
  have h1' := actual_family_affine_event_bound μ ν ρ r mr ir hr h1 hν d N coin mc hi a q ha ha1 hq hq1 hA hQ
    A grp pick b obsGrp L Ag y₀ hfit hgeo hrng hend hsmall S mS
  have h2 := normalized_affine_to_background μ L v (fun i => (hV i).2.1) (fun i => (hV i).1)
    (fun i => (hV i).2.2) S mS
  change _ ≤ 2 * Real.sqrt (∑ g, cost (M g) (v g) (fun _ => 1)) at h2
  rw [show (∑ g, cost (M g) (v g) (fun _ => 1)) = _ from
    Finset.sum_congr rfl (fun g _ => hCost g)] at h2
  exact (abs_sub_le _ _ _).trans (add_le_add h1' h2)

end RarePhysicalFamilyApprox

namespace RarePhysicalFamilyApprox
open RareMaskDensity

theorem background_rendered_eq {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (N : ℕ) :
    rendered μ ν ρ (fun _ (_ : Fin N) => false) = Measure.pi (fun _ : Fin N => μ) := by
  let M := Measure.pi (fun _ : Fin N => μ.prod ν)
  have mb : Measurable (mask (Y:=Y) (fun _ : Fin N => false)) := mask_measurable _
  change (ρ.prod M).map (mask (fun _ : Fin N => false) ∘ Prod.snd) = _
  rw [← Measure.map_map mb measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]
  let h (i : Fin N) : IsProbabilityMeasure ((μ.prod ν).map (letter false)) := inferInstance
  change (Measure.pi (fun _ : Fin N => μ.prod ν)).map (fun z i => letter false (z i)) = _
  rw [Measure.pi_map_pi (f:=fun _ : Fin N => letter false)
    (fun _ => (letter_measurable false).aemeasurable)]
  simp_rw [letter_map]
  rfl
end RarePhysicalFamilyApprox
