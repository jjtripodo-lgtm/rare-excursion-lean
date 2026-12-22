module

public import RareGroupedSource

@[expose] public section

namespace RareGroupedSource
open MeasureTheory Set ProbabilityTheory MeasureTheory.Measure

theorem pi_zip {G : Type*} [Fintype G] {E F : G → Type*}
    [∀ g, MeasurableSpace (E g)] [∀ g, MeasurableSpace (F g)]
    (μ : ∀ g, Measure (E g)) (ν : ∀ g, Measure (F g))
    [∀ g, IsProbabilityMeasure (μ g)] [∀ g, IsProbabilityMeasure (ν g)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map
      (fun z g => (z.1 g,z.2 g)) = Measure.pi (fun g => (μ g).prod (ν g)) := by
  let e (z : (∀ g, E g) × (∀ g,F g)) (g : G) := (z.1 g,z.2 g)
  have me : Measurable e := Measurable.of_eval (fun g =>
    ((measurable_pi_apply g).comp measurable_fst).prodMk
      ((measurable_pi_apply g).comp measurable_snd))
  change _ = _
  let Law := (Measure.pi μ).prod (Measure.pi ν)
  let t (g : G) := (μ g).prod (ν g)
  let C := (Measure.pi t).map (fun w => ((fun g => (w g).1),(fun g => (w g).2)))
  have H : C = Law := by
    refine (FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
      ((FiniteSpanningSetsIn.pi fun i ↦ (μ i).toFiniteSpanningSetsIn).prod
      (FiniteSpanningSetsIn.pi (fun i ↦ (ν i).toFiniteSpanningSetsIn))) ?_).symm
    · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
      · exact (FiniteSpanningSetsIn.pi (fun i ↦ (μ i).toFiniteSpanningSetsIn)).isCountablySpanning
      · exact (FiniteSpanningSetsIn.pi (fun i ↦ (ν i).toFiniteSpanningSetsIn)).isCountablySpanning
    · rintro _ ⟨s, ⟨s, hs, rfl⟩, u, ⟨u, hu, rfl⟩, rfl⟩
      have msplit : Measurable (fun w : ∀ g, E g × F g => ((fun g => (w g).1),(fun g => (w g).2))) :=
        (Measurable.of_eval (fun g => measurable_fst.comp (measurable_pi_apply g))).prodMk
          (Measurable.of_eval (fun g => measurable_snd.comp (measurable_pi_apply g)))
      have hsp : MeasurableSet ((Set.univ.pi s) ×ˢ (Set.univ.pi u)) :=
        (MeasurableSet.pi (Set.toFinite _).countable (fun g hg => hs g hg)).prod
          (MeasurableSet.pi (Set.toFinite _).countable (fun g hg => hu g hg))
      change Law _ = C _
      rw [show C (Set.univ.pi s ×ˢ Set.univ.pi u) = _ from
        Measure.map_apply msplit hsp]
      rw [show (fun w : ∀ g, E g × F g => ((fun g => (w g).1),(fun g => (w g).2))) ⁻¹'
        (Set.univ.pi s ×ˢ Set.univ.pi u) = (Set.univ.pi fun g => s g ×ˢ u g) from by
          ext w; simp [Set.mem_pi,forall_and]]
      unfold Law t
      simp_rw [Measure.pi_pi,Measure.prod_prod,Measure.pi_pi,Finset.prod_mul_distrib]
  change Law.map e = Measure.pi t
  rw [← H]
  unfold C
  have msplit : Measurable (fun w : ∀ g, E g × F g => ((fun g => (w g).1),(fun g => (w g).2))) :=
    (Measurable.of_eval (fun g => measurable_fst.comp (measurable_pi_apply g))).prodMk
      (Measurable.of_eval (fun g => measurable_snd.comp (measurable_pi_apply g)))
  rw [Measure.map_map me msplit]
  rw [show (e ∘ fun w => ((fun g => (w g).1),(fun g => (w g).2))) = id from rfl,Measure.map_id]

theorem pi_fibers {G T E : Type*} [Fintype G] [Fintype T] [DecidableEq G] [MeasurableSpace E]
    (ι : T → G) (μ : Measure E) [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : T => μ)).map (fun z g (i : {i // ι i=g}) => z i.1) =
      Measure.pi (fun g => Measure.pi (fun _ : {i // ι i=g} => μ)) := by
  let e := Equiv.sigmaFiberEquiv ι
  let e₁ := MeasurableEquiv.piCongrLeft (fun _ : T => E) e
  let e₂ := MeasurableEquiv.piCurry (fun (g : G) (_ : {i // ι i=g}) => E)
  have h₁ := (measurePreserving_piCongrLeft (fun _ : T => μ) e).symm e₁
  have h₂ := Measure.infinitePi_map_piCurry (fun (g : G) (_ : {i // ι i=g}) => μ)
  simp only [Measure.infinitePi_eq_pi] at h₂
  change (Measure.pi (fun _ : T => μ)).map (e₂ ∘ e₁.symm) = _
  rw [← Measure.map_map e₂.measurable e₁.symm.measurable,h₁.map_eq]
  exact h₂

end RareGroupedSource

namespace RareGroupedSource
open MeasureTheory ProbabilityTheory Set
open RareRawPathLaw RareAttemptSeparation RareGroupLikelihood RareGroupedIndependence RareMaskDensity
open scoped ENNReal

def fiberProj {T G B : Type*} (obsGrp : T → G) (x : T → B) (g : G)
    (i : {j : T // obsGrp j=g}) := x i.1

theorem fiberProj_measurable {T G B : Type*} [MeasurableSpace B] (obsGrp : T → G) :
    Measurable (fiberProj (B:=B) obsGrp) :=
  Measurable.of_eval (fun g => Measurable.of_eval (fun i : {j : T // obsGrp j=g} =>
    measurable_pi_apply i.1))

/-- An individual family of strip or interior groups forms an exact
observation product when its marked observations stay in disjoint windows.
There is no condition on how the omitted family might overlap this family. -/
theorem physical_family_product {Ω G Y : Type*} [MeasurableSpace Ω] [Fintype G]
    [DecidableEq G] [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (d n : ℕ) (coin : Key → Ω → Bool) (mc : ∀ k, Measurable (coin k))
    (hi : iIndepFun coin ρ)
    (A : Finset ℕ) (grp : ℕ → G) (pick : G → Bool) (b : Bool) (obsGrp : Fin n → G)
    (hfit : ∀ g w i, pick g=b →
      physicalMask d coin (subsetGroup A grp g) n w i=true → obsGrp i=g) :
    let F (g : G) := {i : Fin n // obsGrp i=g}
    let localRender (g : G) (z : (Fin n → Bool) × (F g → Y×Y)) (i : F g) :=
      letter (if pick g=b then z.1 i else false) (z.2 i)
    let ρg (g : G) := ρ.map (physicalMask d coin (subsetGroup A grp g) n)
    (rendered μ ν ρ (partMask d n coin A grp pick b)).map
      (fun x g (i : F g) => x i) =
      Measure.pi (fun g => (((ρg g).prod (Measure.pi (fun _ : F g => μ.prod ν))).map
        (localRender g))) := by
  classical
  let F (g : G) := {i : Fin n // obsGrp i=g}
  let X (g : G) := physicalMask d coin (subsetGroup A grp g) n
  let M := Measure.pi (fun _ : Fin n => μ.prod ν)
  let f (g : G) (z : (Fin n → Bool) × (F g → Y×Y)) (i : F g) :=
    letter (if pick g=b then z.1 i else false) (z.2 i)
  let ρg (g : G) := ρ.map (X g)
  let Mg (g : G) := Measure.pi (fun _ : F g => μ.prod ν)
  have mX (g : G) : Measurable (X g) := physicalMask_measurable d coin mc _ n
  let splitX (w : Ω) (g : G) := X g w
  have mFib₁ : Measurable (fiberProj (B:=Y×Y) obsGrp) := fiberProj_measurable obsGrp
  have mFib₂ : Measurable (fiberProj (B:=Y) obsGrp) := fiberProj_measurable obsGrp
  have mSplitX : Measurable splitX := Measurable.of_eval mX
  have mf (g : G) : Measurable (f g) := by
    apply Measurable.of_eval
    intro i
    have hT : Measurable (fun z : (Fin n → Bool) × (F g → Y×Y) => z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    by_cases h : pick g=b
    · simp only [f,ite_eq_left h]
      have mL : Measurable (fun z : Bool × (Y×Y) => letter z.1 z.2) :=
        measurable_from_prod_countable_right letter_measurable
      exact mL.comp (((measurable_pi_apply i.1).comp measurable_fst).prodMk hT)
    · simp only [f,ite_eq_right h]
      exact (letter_measurable false).comp hT
  let e (z : ((g : G) → Fin n → Bool) × ((g : G) → F g → Y×Y)) (g : G) := (z.1 g,z.2 g)
  have me : Measurable e := Measurable.of_eval (fun g =>
    ((measurable_pi_apply g).comp measurable_fst).prodMk ((measurable_pi_apply g).comp measurable_snd))
  let out (z : (g : G) → (Fin n → Bool) × (F g → Y×Y)) (g : G) := f g (z g)
  have mout : Measurable out :=
    Measurable.of_eval (fun g => (mf g).comp (measurable_pi_apply g))
  have mp (g : G) : IsProbabilityMeasure ((ρg g).prod (Mg g)) := by unfold ρg Mg; infer_instance
  have mp' (g : G) : IsProbabilityMeasure (((ρg g).prod (Mg g)).map (f g)) := inferInstance
  have hmap :
      Measure.pi (fun g => (((ρg g).prod (Mg g)).map (f g))) =
      (Measure.pi (fun g => (ρg g).prod (Mg g))).map out :=
    (Measure.pi_map_pi (fun g => (mf g).aemeasurable)).symm
  have hX : ρ.map splitX = Measure.pi ρg :=
    (actual_group_masks_independent ρ d n coin mc hi A grp).map_fun_eq_pi_map
      (fun g => (mX g).aemeasurable)
  have hM : M.map (fiberProj obsGrp) = Measure.pi Mg := pi_fibers obsGrp (μ.prod ν)
  have hZ : (((Measure.pi ρg).prod (Measure.pi Mg)).map e) =
      Measure.pi (fun g => (ρg g).prod (Mg g)) := pi_zip ρg Mg
  have hzip := Measure.map_prod_map ρ M mSplitX mFib₁
  rw [hX,hM] at hzip
  change _ = Measure.pi (fun g => (((ρg g).prod (Mg g)).map (f g)))
  rw [hmap,← hZ,hzip, Measure.map_map me (mSplitX.prodMap mFib₁),
    Measure.map_map mout (me.comp (mSplitX.prodMap mFib₁))]
  let draw (z : Ω × (Fin n → Y×Y)) := mask (partMask d n coin A grp pick b z.1) z.2
  have mDraw : Measurable draw := mask_random_measurable _
    (fun i => partMask_measurable d n coin A grp pick b mc i)
  change ((ρ.prod M).map draw).map (fiberProj obsGrp) = _
  rw [Measure.map_map mFib₂ mDraw]
  congr 1
  funext z g i
  change letter (partMask d n coin A grp pick b z.1 i) (z.2 i) =
    letter (if pick g=b then X g z.1 i else false) (z.2 i)
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [partMask,decide_eq_true_eq]
  constructor
  · rintro ⟨g',hg',hmask⟩
    have hEq : g'=g := (hfit _ _ _ hg' hmask).symm.trans i.2
    subst g'
    simp [hg',X,hmask]
  · by_cases hg : pick g=b
    · intro hx
      exact ⟨g,hg,by simpa [hg] using hx⟩
    · simp [hg]
end RareGroupedSource

namespace RareGroupedSource
open MeasureTheory ProbabilityTheory Set
open RareRawPathLaw RareAttemptSeparation RareGroupLikelihood RareGroupedIndependence RareMaskDensity

theorem mask_fit_of_windows {Ω G : Type*} [DecidableEq G]
    (d n : ℕ) (coin : Key → Ω → Bool) (A : Finset ℕ) (grp : ℕ → G)
    (pick : G → Bool) (b : Bool) (obsGrp : Fin n → G)
    (h : ∀ j ∈ A, pick (grp j)=b → ∀ i : Fin n, j ≤ i.val → i.val < j+(d+1) → obsGrp i=grp j) :
    ∀ g w i, pick g=b →
      physicalMask d coin (subsetGroup A grp g) n w i=true → obsGrp i=g := by
  classical
  intro g w i hp ha
  unfold physicalMask scheduleFlags at ha
  simp only [decide_eq_true_eq] at ha
  obtain ⟨j,hj,hji,hij⟩ := ha
  have hsub : j ∈ subsetGroup A grp g :=
    RareGroupDensity.accepted_subset_allowed _ _ _ hj
  obtain ⟨hA,hg⟩ := Finset.mem_filter.mp hsub
  have hl := (visitLen_spec (d+1) (by omega) coin w j).2.1
  exact (h j hA (by simpa only [hg] using hp) i hji (by omega)).trans hg

theorem pi_fiber_one {G T E : Type*} [Fintype G] [Fintype T] [DecidableEq G] [MeasurableSpace E]
    (ι : T → G) (μ : Measure E) [IsProbabilityMeasure μ] (g : G) :
    (Measure.pi (fun _ : T => μ)).map (fun x (i : {i // ι i=g}) => x i.1) =
      Measure.pi (fun _ : {i // ι i=g} => μ) := by
  let U (g : G) := {i : T // ι i=g}
  let P (g : G) := Measure.pi (fun _ : U g => μ)
  have hm : (Measure.pi (fun _ : T => μ)).map (fiberProj ι) = Measure.pi P := pi_fibers ι μ
  have h := congrArg (fun (η : Measure ((g : G) → U g → E)) => η.map (fun f => f g)) hm
  rw [Measure.map_map (measurable_pi_apply g) (fiberProj_measurable ι)] at h
  change _ = P g
  rw [show Measure.map (fun x i => x i.1) (Measure.pi (fun _ : T => μ)) =
      (Measure.pi P).map (Function.eval g) from h]
  rw [Measure.pi_map_eval]
  simp [P]

/-- Each probability factor on a spatial fiber is exactly the projection
of the actual single-group raw renderer. -/
theorem physical_local_marginal {Ω G Y : Type*} [MeasurableSpace Ω] [Fintype G] [DecidableEq G]
    [MeasurableSpace Y] (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (n : ℕ)
    (F : Fin n → G) (g : G) (B : Ω → Fin n → Bool) (mB : Measurable B) :
    (rendered μ ν ρ B).map (fun y (i : {i // F i=g}) => y i.1) =
      ((ρ.map B).prod (Measure.pi (fun _ : {i // F i=g} => μ.prod ν))).map
        (fun z i => letter (z.1 i.1) (z.2 i)) := by
  let M := Measure.pi (fun _ : Fin n => μ.prod ν)
  let V := {i : Fin n // F i=g}
  let L := Measure.pi (fun _ : V => μ.prod ν)
  have mR : Measurable (fun x : Fin n → Y×Y => fun i : V => x i.1) :=
    Measurable.of_eval (fun i => measurable_pi_apply i.1)
  have mR' : Measurable (fun x : Fin n → Y => fun i : V => x i.1) :=
    Measurable.of_eval (fun i => measurable_pi_apply i.1)
  have hM : M.map (fun (x : Fin n → Y×Y) (i : V) => x i.1) = L := pi_fiber_one F (μ.prod ν) g
  let H (p : (Fin n → Bool) × (V → Y×Y)) (i : V) :=
    letter (p.1 i) (p.2 i)
  have mh : Measurable H := by
    apply Measurable.of_eval
    intro i
    have mL : Measurable (fun x : Bool × (Y×Y) => letter x.1 x.2) :=
      measurable_from_prod_countable_right letter_measurable
    have h₁ : Measurable (fun p : (Fin n → Bool) × (V → Y×Y) => p.1 i.1) :=
      (measurable_pi_apply i.1).comp measurable_fst
    have h₂ : Measurable (fun p : (Fin n → Bool) × (V → Y×Y) => p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact mL.comp (h₁.prodMk h₂)
  let h := Measure.map_prod_map ρ M mB mR
  have h' : ((ρ.map B).prod L) = (ρ.prod M).map
      (Prod.map B (fun (x : Fin n → Y×Y) (i : V) => x i.1)) := by simpa only [hM] using h
  unfold rendered
  change _ = ((ρ.map B).prod L).map H
  rw [h', Measure.map_map mh (mB.prodMap mR),
    Measure.map_map mR' (mask_random_measurable B (fun i => (measurable_pi_apply i).comp mB))]
  rfl

end RareGroupedSource
