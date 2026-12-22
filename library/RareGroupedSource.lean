module

public import RarePhysicalGroupLikelihood
public import RareGroupedIndependence
public import RareGroupProductNorm
public import RareWordCoordinates

@[expose] public section

namespace RareGroupedSource
open MeasureTheory ProbabilityTheory Set
open RareRawPathLaw RareAttemptSeparation RareGroupLikelihood RareGroupedIndependence
open scoped ENNReal

def owner {G : Type*} (grp : ℕ → G) (k : Key) : G :=
  grp (if k.2.1 then k.2.2 else k.1)

noncomputable def subsetGroup {G : Type*} [DecidableEq G]
    (A : Finset ℕ) (grp : ℕ → G) (g : G) := A.filter (fun j => grp j = g)

theorem physicalMask_measurable {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (coin : Key → Ω → Bool) (mc : ∀ k, Measurable (coin k))
    (A : Finset ℕ) (n : ℕ) :
    Measurable (physicalMask d coin A n) := by
  classical
  let emit (w : Ω) : (A → Fin (d+1)) × (ℕ → Bool) :=
      ((fun j : A => lengthIndex d coin w j),attemptBank coin w)
  have me : Measurable emit :=
    (Measurable.of_eval (fun j : A => lengthIndex_measurable d coin mc j)).prodMk
      (Measurable.of_eval (fun j => mc (j,(false,0))))
  have mf : Measurable (maskFrom A (RareGroupEnvelope.lengthFrom (S:=A) (fun i : Fin (d+1) => (i:ℕ)+1))
    n (fun j (w : ℕ → Bool) => w j)) := Measurable.of_eval (fun i =>
      maskFrom_measurable A _ n _ (fun j => measurable_pi_apply j) i)
  have he : physicalMask d coin A n =
      (maskFrom A (RareGroupEnvelope.lengthFrom (S:=A) (fun i : Fin (d+1) => (i:ℕ)+1))
         n (fun j (w : ℕ → Bool) => w j)) ∘ emit := funext (physicalMask_eq coin A)
  rw [he]
  exact mf.comp me

/-- Actual physical masks of all attempt groups are independent. This does
not require disjoint *observation* supports; it only uses disjoint source
coin keys by origin, so it is valid for overlapping strip/interior masks. -/
theorem actual_group_masks_independent {Ω G : Type*} [MeasurableSpace Ω] [DecidableEq G]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (d n : ℕ) (coin : Key → Ω → Bool)
    (mc : ∀ k, Measurable (coin k)) (hi : iIndepFun coin ρ)
    (A : Finset ℕ) (grp : ℕ → G) :
    iIndepFun (fun g => physicalMask d coin (subsetGroup A grp g) n) ρ := by
  classical
  let β (g : G) := {k : Key // owner grp k = g}
  let addr (x : (g : G) × β g) := x.2.val
  have haddr : Function.Injective addr := by
    rintro ⟨g,⟨k,hk⟩⟩ ⟨g',⟨k',hk'⟩⟩ he
    change k=k' at he
    subst k'
    have hg := hk.symm.trans hk'
    cases hg
    rfl
  let localCoin (g : G) (k : Key) (v : β g → Bool) :=
    if h : owner grp k = g then v ⟨k,h⟩ else false
  have ml (g : G) (k : Key) : Measurable (localCoin g k) := by
    by_cases h : owner grp k = g
    · simpa only [localCoin,dite_eq_left h] using (measurable_pi_apply (⟨k,h⟩ : β g))
    · simp only [localCoin,dite_eq_right h]; exact measurable_const
  have h := (RareGroupProductNorm.independent_windows ρ coin mc hi addr haddr).comp
    (fun g => physicalMask d (localCoin g) (subsetGroup A grp g) n)
    (fun g => physicalMask_measurable d _ (ml g) _ n)
  convert h using 1
  funext g w
  let U := subsetGroup A grp g
  let v (k : β g) := coin k w
  let t := localCoin g
  have hgrp (j : ℕ) (hj : j∈U) : grp j=g := (Finset.mem_filter.mp hj).2
  have hs (j : ℕ) (hj : j∈U) : attemptBank coin w j = attemptBank t v j := by
    simp [attemptBank,t,localCoin,owner,hgrp j hj,v]
  have hl (j : ℕ) (hj : j∈U) : visitLen (d+1) (by omega) coin w j =
      visitLen (d+1) (by omega) t v j := by
    unfold visitLen
    apply Nat.find_congr'
    intro k
    simp [t,localCoin,owner,hgrp j hj,v]
  let a (j : ℕ) := if j ∈ U then attemptBank coin w j else false
  let b (j : ℕ) := if j ∈ U then attemptBank t v j else false
  let l := visitLen (d+1) (by omega) coin w
  let l' := visitLen (d+1) (by omega) t v
  have ha (j : ℕ) : a j = b j := by
    by_cases hj : j∈U <;> simp [a,b,hj,hs]
  have hsub (j : ℕ) (h : a j = true) : j∈U := by
    by_contra hj; simp [a,hj] at h
  have hA := RareGroupedIndependence.accepted_congr a b l l' n
    (fun j _ => ha j) (fun j _ hj => hl j (hsub j hj))
  change scheduleFlags l n (accepted a l n) = scheduleFlags l' n (accepted b l' n)
  rw [← hA]
  have href (j : ℕ) (hj : j∈accepted a l n) : l j=l' j :=
    hl j (hsub j (accepted_is_earlier_attempt a l j n hj).2)
  funext i
  unfold scheduleFlags
  congr 1
  apply propext
  constructor <;> rintro ⟨j,hj,hji,hij⟩
  · exact ⟨j,hj,hji,by simpa only [href j hj] using hij⟩
  · exact ⟨j,hj,hji,by simpa only [href j hj]⟩
end RareGroupedSource

namespace RareGroupedSource
open RareRawPathLaw RareAttemptSeparation RareGroupLikelihood RareGroupedIndependence

/-- Literal capped grouped rendering flags are the OR of independently
sampled physical group masks. Overlap among different groups is allowed. -/
theorem grouped_mask_union {Ω G : Type*} [DecidableEq G]
    (d n : ℕ) (coin : Key → Ω → Bool) (A : Finset ℕ) (grp : ℕ → G) (w : Ω) (i : Fin n) :
    let st (j : ℕ) := if j∈A then attemptBank coin w j else false
    let len := visitLen (d+1) (by omega) coin w
    scheduleFlags len n (grouped st len grp n) i = true ↔
      ∃ g, physicalMask d coin (subsetGroup A grp g) n w i = true := by
  classical
  let st (j : ℕ) := if j∈A then attemptBank coin w j else false
  let len := visitLen (d+1) (by omega) coin w
  have H (g : G) :
      (grouped st len grp n).filter (fun j => grp j=g) =
        accepted (fun j => if j∈subsetGroup A grp g then attemptBank coin w j else false) len n := by
    rw [group_restrict st len grp g n]
    congr 1
    funext j
    by_cases h1 : j∈A <;> by_cases h2 : grp j=g <;> simp [st,subsetGroup,h1,h2]
  change scheduleFlags len n (grouped st len grp n) i = true ↔ _
  change scheduleFlags len n (grouped st len grp n) i = true ↔
    ∃ g, scheduleFlags len n
      (accepted (fun j => if j∈subsetGroup A grp g then attemptBank coin w j else false) len n) i = true
  simp only [← H,scheduleFlags,decide_eq_true_eq,Finset.mem_filter]
  constructor
  · rintro ⟨j,hj,hlt,hil⟩
    exact ⟨grp j,j,⟨hj,rfl⟩,hlt,hil⟩
  · rintro ⟨g,j,⟨hj,_⟩,hlt,hil⟩
    exact ⟨j,hj,hlt,hil⟩
end RareGroupedSource

namespace RareGroupedSource
open MeasureTheory ProbabilityTheory Set
open RareRawPathLaw RareAttemptSeparation RareGroupLikelihood RareGroupedIndependence RareMaskDensity
open scoped ENNReal

noncomputable def partMask {Ω G : Type*} [DecidableEq G]
    (d n : ℕ) (coin : Key → Ω → Bool) (A : Finset ℕ) (grp : ℕ → G)
    (pick : G → Bool) (b : Bool) (w : Ω) (i : Fin n) : Bool := by
  classical
  exact decide (∃ g, pick g = b ∧ physicalMask d coin (subsetGroup A grp g) n w i = true)

theorem partMask_measurable {Ω G : Type*} [MeasurableSpace Ω] [Countable G] [DecidableEq G]
    (d n : ℕ) (coin : Key → Ω → Bool) (A : Finset ℕ) (grp : ℕ → G) (pick : G → Bool) (b : Bool)
    (mc : ∀ k, Measurable (coin k)) (i : Fin n) :
    Measurable (fun w => partMask d n coin A grp pick b w i) := by
  classical
  have hm (g : G) : Measurable (fun w => physicalMask d coin (subsetGroup A grp g) n w i) :=
    (measurable_pi_apply i).comp (physicalMask_measurable d coin mc _ n)
  have he : {w | ∃ g, pick g = b ∧ physicalMask d coin (subsetGroup A grp g) n w i = true} =
    ⋃ g : G, {w : Ω | pick g = b} ∩ (fun w => physicalMask d coin (subsetGroup A grp g) n w i) ⁻¹' {true} := by
    ext w; simp
  have mm : MeasurableSet {w | ∃ g, pick g = b ∧ physicalMask d coin (subsetGroup A grp g) n w i = true} := by
    rw [he]
    exact MeasurableSet.iUnion (fun g => (MeasurableSet.const _).inter ((hm g) (measurableSet_singleton true)))
  unfold partMask
  convert (@Measurable.ite Ω Bool (fun _ => true) (fun _ => false) _ _
    (fun w => ∃ g, pick g = b ∧ physicalMask d coin (subsetGroup A grp g) n w i = true)
    (Classical.decPred _) mm measurable_const measurable_const) using 1
  funext w
  by_cases h : ∃ g, pick g = b ∧ physicalMask d coin (subsetGroup A grp g) n w i = true <;> simp [h]

end RareGroupedSource

namespace RareGroupedSource
open MeasureTheory ProbabilityTheory Set
open RareRawPathLaw RareAttemptSeparation RareGroupLikelihood RareGroupedIndependence RareMaskDensity

theorem partMask_independent {Ω G : Type*} [MeasurableSpace Ω] [Countable G] [DecidableEq G]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (d n : ℕ) (coin : Key → Ω → Bool)
    (mc : ∀ k, Measurable (coin k)) (hi : iIndepFun coin ρ)
    (A : Finset ℕ) (grp : ℕ → G) (pick : G → Bool) :
    IndepFun (partMask d n coin A grp pick false) (partMask d n coin A grp pick true) ρ := by
  classical
  let J (b : Bool) := {g : G | pick g = b}
  have hd : Disjoint (J false) (J true) := by
    rw [Set.disjoint_left]
    intro g hg ht
    exact Bool.noConfusion ((show pick g=false from hg).symm.trans (show pick g=true from ht))
  let X (g : G) := physicalMask d coin (subsetGroup A grp g) n
  have mX (g : G) : Measurable (X g) := physicalMask_measurable d coin mc _ n
  have hi' : iIndepFun X ρ := actual_group_masks_independent ρ d n coin mc hi A grp
  let R (b : Bool) (v : J b → Fin n → Bool) (i : Fin n) :=
    if ∃ g : J b, v g i = true then true else false
  have mR (b : Bool) : Measurable (R b) := by
    apply Measurable.of_eval
    intro i
    have he : {v : J b → Fin n → Bool | ∃ g : J b, v g i = true} =
          ⋃ g : J b, (fun v : J b → Fin n → Bool => v g i) ⁻¹' {true} := by ext v; simp
    have hm : MeasurableSet {v : J b → Fin n → Bool | ∃ g : J b, v g i = true} := by
      rw [he]
      exact MeasurableSet.iUnion (fun g =>
        ((measurable_pi_apply i).comp (measurable_pi_apply g)) (measurableSet_singleton true))
    exact Measurable.ite hm measurable_const measurable_const
  have h := (hi'.indepFun_set (J false) (J true) hd mX).comp (mR false) (mR true)
  have hR (b : Bool) : (R b ∘ (fun w (g : J b) => X g w)) = partMask d n coin A grp pick b := by
    funext w i
    change (if ∃ g : J b, X g w i = true then true else false) =
      decide (∃ g, pick g = b ∧ X g w i = true)
    have he : (∃ g : J b, X g w i=true) ↔ (∃ g, pick g=b ∧ X g w i=true) := ⟨
      fun ⟨g,hg⟩ => ⟨g,g.2,hg⟩, fun ⟨g,hg,h⟩ => ⟨⟨g,hg⟩,h⟩⟩
    simp [he]
  rw [hR,hR] at h
  exact h

theorem grouped_mask_parts {Ω G : Type*} [DecidableEq G]
    (d n : ℕ) (coin : Key → Ω → Bool) (A : Finset ℕ) (grp : ℕ → G)
    (pick : G → Bool) (w : Ω) (i : Fin n) :
    let st (j : ℕ) := if j∈A then attemptBank coin w j else false
    let len := visitLen (d+1) (by omega) coin w
    (partMask d n coin A grp pick true w i || partMask d n coin A grp pick false w i) =
      scheduleFlags len n (grouped st len grp n) i := by
  classical
  dsimp only
  apply Bool.eq_iff_iff.mpr
  have hU := grouped_mask_union d n coin A grp w i
  dsimp only at hU
  rw [hU]
  simp only [Bool.or_eq_true,partMask,decide_eq_true_eq]
  constructor
  · rintro (⟨g,_,hg⟩|⟨g,_,hg⟩) <;> exact ⟨g,hg⟩
  · rintro ⟨g,hg⟩
    cases h : pick g
    · exact Or.inr ⟨g,h,hg⟩
    · exact Or.inl ⟨g,h,hg⟩

noncomputable def physicalGroupedMask {Ω G : Type*} [DecidableEq G]
    (d n : ℕ) (coin : Key → Ω → Bool) (A : Finset ℕ) (grp : ℕ → G) (w : Ω) : Fin n → Bool :=
  let st (j : ℕ) := if j∈A then attemptBank coin w j else false
  let len := visitLen (d+1) (by omega) coin w
  scheduleFlags len n (grouped st len grp n)

/-- Exact core of the overlapping-strip step: the actual grouped raw
unlabelled renderer admits strips-first/interiors-second sampling, where
both families of masks retain their original independent-coin laws. -/
theorem physical_overlay {Ω G Y : Type*} [MeasurableSpace Ω] [Countable G] [DecidableEq G]
    [MeasurableSpace Y] (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (d n : ℕ) (coin : Key → Ω → Bool)
    (mc : ∀ k, Measurable (coin k)) (hi : iIndepFun coin ρ)
    (A : Finset ℕ) (grp : ℕ → G) (pick : G → Bool) :
    let S := partMask d n coin A grp pick false
    let I := partMask d n coin A grp pick true
    rendered μ ν ρ (physicalGroupedMask d n coin A grp) =
      rendered μ ν ((ρ.map S).prod (ρ.map I)) (fun z i => z.2 i || z.1 i) := by
  classical
  let S := partMask d n coin A grp pick false
  let I := partMask d n coin A grp pick true
  let M := Measure.pi (fun _ : Fin n => μ.prod ν)
  let f (x : ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Y×Y)) :=
    mask (fun i => x.1.2 i || x.1.1 i) x.2
  have mS : Measurable S := Measurable.of_eval (fun i =>
    partMask_measurable d n coin A grp pick false mc i)
  have mI : Measurable I := Measurable.of_eval (fun i =>
    partMask_measurable d n coin A grp pick true mc i)
  have mF : Measurable f := mask_random_measurable (fun z : (Fin n → Bool) × (Fin n → Bool) => fun i => z.2 i || z.1 i) (fun i => by
    have h₁ : Measurable (fun z : (Fin n → Bool) × (Fin n → Bool) => z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have h₂ : Measurable (fun z : (Fin n → Bool) × (Fin n → Bool) => z.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    exact (Measurable.of_discrete (f := fun x : Bool×Bool => x.1 || x.2)).comp (h₁.prodMk h₂))
  have hprod := (partMask_independent ρ d n coin mc hi A grp pick).map_prod_eq_prod_map_map
    mS.aemeasurable mI.aemeasurable
  change _ = (((ρ.map S).prod (ρ.map I)).prod M).map f
  rw [← hprod]
  have hm : Measurable (fun w => (S w,I w)) := mS.prodMk mI
  have h := Measure.map_prod_map ρ M hm (measurable_id (α:=Fin n → Y×Y))
  rw [Measure.map_id] at h
  rw [h, Measure.map_map mF (hm.prodMap measurable_id)]
  unfold rendered
  congr 1
  funext z
  change mask (physicalGroupedMask d n coin A grp z.1) z.2 =
    mask (fun i => I z.1 i || S z.1 i) z.2
  congr 1
  funext i
  exact (grouped_mask_parts d n coin A grp pick z.1 i).symm
end RareGroupedSource

namespace RareGroupedSource
open MeasureTheory ProbabilityTheory Set
open RareRawPathLaw RareAttemptSeparation RareGroupLikelihood RareGroupedIndependence RareMaskDensity
variable {Ω G Y : Type*} [MeasurableSpace Ω] [Countable G] [DecidableEq G] [MeasurableSpace Y]

theorem rendered_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure A) {n : ℕ} (f : A → B) (mf : Measurable f) (b : B → Fin n → Bool)
    (mb : ∀ i, Measurable (fun v => b v i)) :
    rendered μ ν (ρ.map f) b = rendered μ ν ρ (b ∘ f) := by
  let M := Measure.pi (fun _ : Fin n => μ.prod ν)
  have h := Measure.map_prod_map ρ M mf (measurable_id (α:=Fin n → Y×Y))
  rw [Measure.map_id] at h
  unfold rendered
  change (((ρ.map f).prod M).map _) = _
  rw [h,Measure.map_map (mask_random_measurable b mb) (mf.prodMap measurable_id)]
  rfl

theorem or_false_id {n : ℕ} : (fun z : (Fin n → Bool) × (Fin n → Bool) => fun i =>
    z.2 i || false) = Prod.snd := by
  funext z i
  simp

theorem strip_removed_physical_bound (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (d n : ℕ) (coin : Key → Ω → Bool)
    (mc : ∀ k, Measurable (coin k)) (hi : iIndepFun coin ρ)
    (A : Finset ℕ) (grp : ℕ → G) (pick : G → Bool) (C : ℝ)
    (hstrip : ∀ T : Set (Fin n → Y), MeasurableSet T →
      |(rendered μ ν ρ (partMask d n coin A grp pick false)).real T -
        (rendered μ ν ρ (fun _ (_ : Fin n) => false)).real T| ≤ C)
    (T : Set (Fin n → Y)) (mT : MeasurableSet T) :
    |(rendered μ ν ρ (physicalGroupedMask d n coin A grp)).real T -
      (rendered μ ν ρ (partMask d n coin A grp pick true)).real T| ≤ C := by
  let S := partMask d n coin A grp pick false
  let I := partMask d n coin A grp pick true
  let νS := ρ.map S
  let νI := ρ.map I
  have mS : Measurable S := Measurable.of_eval (fun i =>
    partMask_measurable d n coin A grp pick false mc i)
  have mI : Measurable I := Measurable.of_eval (fun i =>
    partMask_measurable d n coin A grp pick true mc i)
  have hSprob : IsProbabilityMeasure νS := by unfold νS; infer_instance
  have hIprob : IsProbabilityMeasure νI := by unfold νI; infer_instance
  have h1 : rendered μ ν ρ (physicalGroupedMask d n coin A grp) =
      rendered μ ν (νS.prod νI) (fun z i => z.2 i || z.1 i) :=
    physical_overlay μ ν ρ d n coin mc hi A grp pick
  have h2 : rendered μ ν (νS.prod νI) (fun z i => z.2 i || false) =
      rendered μ ν ρ I := by
    rw [or_false_id]
    change rendered μ ν (νS.prod νI) (id ∘ Prod.snd) = _
    rw [← rendered_map μ ν (νS.prod νI) Prod.snd measurable_snd id (fun i => measurable_pi_apply i),
      Measure.map_snd_prod,measure_univ,one_smul]
    exact rendered_map μ ν ρ I mI id (fun i => measurable_pi_apply i)
  rw [h1,← h2]
  have hc := strip_comparison_survives_interior μ ν νS νI id
    (fun _ (_ : Fin n) => false) id (fun i => measurable_pi_apply i) (fun _ => measurable_const)
    (fun i => measurable_pi_apply i) C (fun E mE => by
      rw [rendered_map μ ν ρ S mS id (fun i => measurable_pi_apply i),
        rendered_map μ ν ρ S mS (fun _ (_ : Fin n) => false) (fun _ => measurable_const)]
      exact hstrip E mE) T mT
  exact hc
end RareGroupedSource

namespace RareGroupedSource
open MeasureTheory ProbabilityTheory Set
open RareRawPathLaw RareAttemptSeparation RareGroupLikelihood RareGroupedIndependence RareMaskDensity
  RareRawRN RareWordCoordinates

theorem grouped_congr_starts {G : Type*} (st st' : ℕ → Bool) (len : ℕ → ℕ) (grp : ℕ → G)
    (n : ℕ) (h : ∀ j<n, st j=st' j) :
    grouped st len grp n = grouped st' len grp n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (fun j hj => h j (by omega))
    rw [grouped,grouped,← he,h n (by omega)]

/-- Exact relation to the actual recursively encoded raw-word renderer used
in the original stationary HMM omitted-event theorem. -/
theorem physical_overlay_coordinates {Ω G Y : Type*} [MeasurableSpace Ω] [Countable G]
    [DecidableEq G] [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (d n : ℕ) (coin : Key → Ω → Bool)
    (mc : ∀ k, Measurable (coin k)) (I : Finset ℕ) (grp : ℕ → G) (pick : G → Bool) :
    (((ρ.prod (nullWord (μ.prod ν) n)).map
      (groupedRaw (d+1) (by omega) (suppressStart I coin) grp n)).map (wordEquiv n)) =
      rendered μ ν ρ (physicalGroupedMask d n coin ((Finset.range n) \ I) grp) := by
  classical
  let A := (Finset.range n) \ I
  let X := groupedRaw (Y:=Y) (d+1) (by omega) (suppressStart I coin) grp n
  let W := nullWord (μ.prod ν) n
  let M := Measure.pi (fun _ : Fin n => μ.prod ν)
  let P := physicalGroupedMask d n coin A grp
  have mX : Measurable X := groupedRaw_measurable _ _ _ (fun k => by
    unfold suppressStart
    split
    · exact measurable_const
    · exact mc k) grp n
  have mP (i : Fin n) : Measurable (fun w => P w i) := by
    have he (w : Ω) : P w i =
      (partMask d n coin A grp pick true w i || partMask d n coin A grp pick false w i) :=
      (grouped_mask_parts d n coin A grp pick w i).symm
    simp_rw [he]
    have h₁ : Measurable (fun w => partMask d n coin A grp pick true w i) :=
      partMask_measurable d n coin A grp pick true mc i
    have h₂ : Measurable (fun w => partMask d n coin A grp pick false w i) :=
      partMask_measurable d n coin A grp pick false mc i
    exact (Measurable.of_discrete (f := fun x : Bool×Bool => x.1 || x.2)).comp (h₁.prodMk h₂)
  have hX (w : Ω) (z : Word (Y×Y) n) : X (w,z) = render n (P w) z := by
    let len := visitLen (d+1) (by omega) coin w
    let st (j : ℕ) := if j∈A then attemptBank coin w j else false
    let st' (j : ℕ) := suppressStart I coin (j,(false,0)) w
    have hL : visitLen (d+1) (by omega) (suppressStart I coin) w = len :=
      funext (suppressStart_visitLen I (d+1) (by omega) coin w)
    have hA (j : ℕ) (hj : j<n) : st' j=st j := by
      by_cases he : j∈I <;> simp [st,st',A,suppressStart,attemptBank,Finset.mem_sdiff,
        Finset.mem_range,hj,he]
    change render n (scheduleFlags _ _ (grouped st' _ grp n)) z =
      render n (scheduleFlags len n (grouped st len grp n)) z
    rw [hL,grouped_congr_starts st' st len grp n hA]
  change ((ρ.prod W).map X).map (wordEquiv n) = rendered μ ν ρ P
  rw [Measure.map_map (wordEquiv n).measurable mX]
  unfold rendered
  ext T mT
  rw [Measure.map_apply ((wordEquiv n).measurable.comp mX) mT,
    Measure.map_apply (mask_random_measurable P mP) mT,
    Measure.prod_apply (mT.preimage ((wordEquiv n).measurable.comp mX)),
    Measure.prod_apply (mT.preimage (mask_random_measurable P mP))]
  apply lintegral_congr
  intro w
  have hm : Measurable (fun z : Word (Y×Y) n => wordEquiv n (render n (P w) z)) :=
    (wordEquiv n).measurable.comp (render_measurable n (P w))
  have he :
      W.map (fun z => wordEquiv n (render n (P w) z)) =
        M.map (mask (P w)) := by
    change W.map (wordEquiv n ∘ render n (P w)) = _
    rw [← Measure.map_map (wordEquiv n).measurable (render_measurable n (P w)),
      render_map μ ν n (P w), (emissionCoordinates μ ν n (P w)).map_eq]
    symm
    let hP (j : Fin n) : IsProbabilityMeasure ((μ.prod ν).map (letter (P w j))) := inferInstance
    rw [show M.map (mask (P w)) =
      Measure.pi (fun j : Fin n => (μ.prod ν).map (letter (P w j))) from
      Measure.pi_map_pi (fun j => (letter_measurable (P w j)).aemeasurable)]
    simp_rw [letter_map]
  have hT := congrArg (fun η : Measure (Fin n → Y) => η T) he
  rw [Measure.map_apply hm mT, Measure.map_apply (mask_measurable _) mT] at hT
  have hc : (fun z : Word (Y×Y) n => wordEquiv n (X (w,z))) =
      (fun z => wordEquiv n (render n (P w) z)) := by funext z; rw [hX]
  change W ((fun z => wordEquiv n (X (w,z))) ⁻¹' T) = _
  rw [hc]
  exact hT
end RareGroupedSource

namespace RareGroupedSource
open MeasureTheory ProbabilityTheory Set
open RareRawPathLaw RareRawRN RareWordCoordinates RareMaskDensity RareGroupLikelihood

/-- The original stationary observation law versus strip-free interior
word, using real finite observation events and the exact three coupling
budgets plus terminal start suppression and raw strip comparison. -/
theorem stationary_strips_to_interiors {Ω G Y : Type*} [MeasurableSpace Ω] [Countable G]
    [DecidableEq G] [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (d n : ℕ) (coin : Key → Ω → Bool)
    (mc : ∀ k, Measurable (coin k)) (hi : iIndepFun coin ρ)
    {a q : ℝ} (ha : 0≤a) (ha1 : a≤1) (hq : 0≤q) (hq1 : q<1)
    (hm : ∀ k b, ρ (coin k ⁻¹' {b}) = transition a q k.2.1 b)
    (I : Finset ℕ) (grp : ℕ → G) (pick : G → Bool) (cut : Finset ℕ)
    (hcut : ∀ j, grp j ≠ grp (j+1) → j+1 ∈ cut) (C : ℝ)
    (hstrip : ∀ T : Set (Fin n → Y), MeasurableSet T →
      |(rendered μ ν ρ (partMask d n coin ((Finset.range n) \ I) grp pick false)).real T -
        (rendered μ ν ρ (fun _ (_ : Fin n) => false)).real T| ≤ C)
    (T : Set (Fin n → Y)) (mT : MeasurableSet T) :
    |((observedWord (transition a q) μ ν (stationary a q) n).map (wordEquiv n)).real T -
      (rendered μ ν ρ (partMask d n coin ((Finset.range n) \ I) grp pick true)).real T| ≤
      a/(1-q+a) + (n:ℝ)*a*q^(d+1) + (cut.card:ℝ)*((d+1:ℕ):ℝ)^2*a^2 + (I.card:ℝ)*a + C := by
  have h1 := stationary_to_suppressed_grouped ρ μ ν ha ha1 hq hq1 coin mc hi hm
    (d+1) n (by omega) grp cut I hcut ((wordEquiv n) ⁻¹' T) (mT.preimage (wordEquiv n).measurable)
  rw [← map_measureReal_apply (wordEquiv n).measurable mT,
      ← map_measureReal_apply (wordEquiv n).measurable mT,
      physical_overlay_coordinates μ ν ρ d n coin mc I grp pick] at h1
  have h2 := strip_removed_physical_bound μ ν ρ d n coin mc hi ((Finset.range n) \ I) grp pick C hstrip T mT
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)
end RareGroupedSource
