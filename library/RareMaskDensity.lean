module

public import RareRawProductStrip

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareMaskDensity
variable {Y : Type*} [MeasurableSpace Y]

def letter (b : Bool) (z : Y×Y) : Y := cond b z.2 z.1

theorem letter_measurable (b : Bool) : Measurable (letter (Y:=Y) b) := by
  cases b
  · exact measurable_fst
  · exact measurable_snd

theorem letter_map (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (b : Bool) : (μ.prod ν).map (letter b) = cond b ν μ := by
  cases b
  · change (μ.prod ν).map Prod.fst = μ
    simp [Measure.map_fst_prod]
  · change (μ.prod ν).map Prod.snd = ν
    simp [Measure.map_snd_prod]

def mask {ι : Type*} (b : ι → Bool) (z : ι → Y×Y) (i : ι) : Y := letter (b i) (z i)

theorem mask_measurable {ι : Type*} (b : ι → Bool) : Measurable (mask (Y:=Y) b) :=
  Measurable.of_eval (fun i => (letter_measurable (b i)).comp (measurable_pi_apply i))

noncomputable def maskDensity {ι : Type*} [Fintype ι] (r : Y → ℝ) (b : ι → Bool)
    (z : ι → Y) : ℝ := ∏ i, cond (b i) (r (z i)) 1

theorem maskDensity_measurable {ι : Type*} [Fintype ι] (r : Y → ℝ) (mr : Measurable r)
    (b : ι → Bool) : Measurable (maskDensity r b) := by
  unfold maskDensity
  apply Finset.measurable_prod
  intro i _
  cases b i
  · exact measurable_const
  · exact mr.comp (measurable_pi_apply i)

theorem masked_tape_density {ι : Type*} [Fintype ι] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (ir : Integrable r μ) (h0 : ∀ y, 0 ≤ r y)
    (h1 : (∫ y, r y ∂μ) = 1)
    (hν : μ.withDensity (fun y => ENNReal.ofReal (r y)) = ν)
    (b : ι → Bool) :
    (Measure.pi (fun _ : ι => μ.prod ν)).map (mask b) =
      (Measure.pi (fun _ : ι => μ)).withDensity (fun y => ENNReal.ofReal (maskDensity r b y)) := by
  let f (i : ι) (y : Y) := cond (b i) (r y) 1
  let hM (i : ι) : IsProbabilityMeasure ((μ.prod ν).map (letter (b i))) := by
    rw [letter_map]
    cases b i <;> simp only [Bool.cond_false, Bool.cond_true] <;> infer_instance
  rw [show (Measure.pi (fun _ : ι => μ.prod ν)).map (mask b) =
    Measure.pi (fun i => (μ.prod ν).map (letter (b i))) from Measure.pi_map_pi
      (fun i => (letter_measurable (b i)).aemeasurable)]
  have hi (i : ι) : (μ.prod ν).map (letter (b i)) = μ.withDensity (fun y => ENNReal.ofReal (f i y)) := by
    rw [letter_map]
    cases h : b i
    · simp [f,h]
    · simpa [f,h] using hν.symm
  simp_rw [hi]
  have int (i : ι) : Integrable (f i) μ := by
    cases h : b i
    · simp [f,h]
    · simpa [f,h] using ir
  have nz (i : ι) (y : Y) : 0 ≤ f i y := by cases h : b i <;> simp [f,h,h0]
  have nu (i : ι) : (∫ y, f i y ∂μ) = 1 := by cases h : b i <;> simp [f,h,h1]
  exact RareRawProductStrip.pi_withDensity_joint (fun _ : ι => μ) f int nz nu
end RareMaskDensity

namespace RareMaskDensity
open ProbabilityTheory

variable {ι G Ω Y : Type*} [Fintype ι] [Fintype G] [MeasurableSpace Y]

def chooseDonor (k : Option G) (z : Y × (G → Y)) : Y :=
  k.elim z.1 z.2

omit [Fintype G] in
theorem chooseDonor_measurable (k : Option G) : Measurable (chooseDonor (Y:=Y) k) := by
  cases k with
  | none => exact measurable_fst
  | some g =>
    change Measurable (fun z : Y × (G → Y) => z.2 g)
    exact (measurable_pi_apply g).comp measurable_snd

theorem chooseDonor_law (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : Option G) :
    (μ.prod (Measure.pi (fun _ : G => ν))).map (chooseDonor k) =
      _root_.cond k.isSome ν μ := by
  classical
  cases k with
  | none =>
    change (μ.prod (Measure.pi (fun _ : G => ν))).map Prod.fst = μ
    simp [Measure.map_fst_prod]
  | some g =>
    rw [show chooseDonor (Y:=Y) (.some g) = (fun f => f g) ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_pi_apply g) measurable_snd,
        Measure.map_snd_prod, measure_univ,one_smul, Measure.pi_map_eval]
    simp

def donorWord (K : ι → Option G) (w : ι → Y × (G → Y)) (i : ι) : Y :=
  chooseDonor (K i) (w i)

omit [Fintype ι] [Fintype G] in
theorem donorWord_measurable (K : ι → Option G) :
    Measurable (donorWord (Y:=Y) K) :=
  Measurable.of_eval (fun i => (chooseDonor_measurable (K i)).comp (measurable_pi_apply i))

/-- The rare donor at each physical time is arbitrary once the masks have
been fixed. Selecting a different rare tape cannot reveal a group label. -/
theorem donorWord_law (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (K : ι → Option G) :
    (Measure.pi (fun _ : ι => μ.prod (Measure.pi (fun _ : G => ν)))).map (donorWord K) =
      (Measure.pi (fun _ : ι => μ.prod ν)).map (mask (fun i => (K i).isSome)) := by
  rw [show (Measure.pi (fun _ : ι => μ.prod (Measure.pi (fun _ : G => ν)))).map (donorWord K) =
    Measure.pi (fun i => (μ.prod (Measure.pi (fun _ : G => ν))).map (chooseDonor (K i))) from by
    let h (i : ι) : IsProbabilityMeasure
      ((μ.prod (Measure.pi (fun _ : G => ν))).map (chooseDonor (K i))) := by
      rw [chooseDonor_law]
      cases K i <;> simp only [Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true] <;> infer_instance
    exact Measure.pi_map_pi (fun i => (chooseDonor_measurable (K i)).aemeasurable)]
  rw [show (Measure.pi (fun _ : ι => μ.prod ν)).map (mask (fun i => (K i).isSome)) =
    Measure.pi (fun i => (μ.prod ν).map (letter (K i).isSome)) from by
    let h (i : ι) : IsProbabilityMeasure ((μ.prod ν).map (letter (K i).isSome)) := by
      rw [letter_map]
      cases K i <;> simp only [Option.isSome_none,Option.isSome_some,Bool.cond_false,Bool.cond_true] <;> infer_instance
    exact Measure.pi_map_pi (fun i => (letter_measurable (K i).isSome).aemeasurable)]
  simp_rw [chooseDonor_law,letter_map]

end RareMaskDensity

namespace RareMaskDensity
variable {ι G Ω Y : Type*} [Fintype ι] [Fintype G] [MeasurableSpace Y] [MeasurableSpace Ω]

/-- The fixed-mark overlay identity survives averaging over the original
unobserved marked starts. The chosen donor may vary arbitrarily with the
marks, but not with the tape values. -/
theorem donorWord_mixture (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure Ω) (K : Ω → ι → Option G)
    [MeasurableSpace (Option G)] [DiscreteMeasurableSpace (Option G)]
    (mK : ∀ i, Measurable (fun ω => K ω i)) :
    (ρ.prod (Measure.pi (fun _ : ι => μ.prod (Measure.pi (fun _ : G => ν))))).map
      (fun z => donorWord (K z.1) z.2) =
    (ρ.prod (Measure.pi (fun _ : ι => μ.prod ν))).map
      (fun z => mask (fun i => (K z.1 i).isSome) z.2) := by
  classical
  have mL : Measurable (fun z : Ω × (ι → Y × (G → Y)) => donorWord (K z.1) z.2) := by
    apply Measurable.of_eval
    intro i
    have mt : Measurable (fun z : Ω × (ι → Y × (G → Y)) => z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hp : Measurable (fun x : Option G × (Y × (G → Y)) => chooseDonor x.1 x.2) :=
      measurable_from_prod_countable_right chooseDonor_measurable
    exact hp.comp (((mK i).comp measurable_fst).prodMk mt)
  have mR : Measurable (fun z : Ω × (ι → Y × Y) => mask (fun i => (K z.1 i).isSome) z.2) := by
    apply Measurable.of_eval
    intro i
    have mt : Measurable (fun z : Ω × (ι → Y × Y) => z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hp : Measurable (fun x : Option G × (Y × Y) => letter x.1.isSome x.2) :=
      measurable_from_prod_countable_right (fun k => letter_measurable k.isSome)
    exact hp.comp (((mK i).comp measurable_fst).prodMk mt)
  ext S mS
  rw [Measure.map_apply mL mS, Measure.map_apply mR mS,
    Measure.prod_apply (mL mS), Measure.prod_apply (mR mS)]
  apply lintegral_congr
  intro ω
  have he := congrArg (fun η : Measure (ι → Y) => η S) (donorWord_law μ ν (K ω))
  rw [Measure.map_apply (donorWord_measurable _) mS, Measure.map_apply (mask_measurable _) mS] at he
  exact he
end RareMaskDensity

namespace RareMaskDensity
variable {Ω Z B : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace B]

/-- Applying a common random observation rule cannot increase a uniform
raw-event discrepancy. In particular the same random interior overlay can
be applied to strip-bearing and background tapes. -/
theorem common_kernel_contract (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Measure Z) [IsProbabilityMeasure κ]
    (emit : Ω × Z → B) (me : Measurable emit) (C : ℝ)
    (hb : ∀ s : Set Ω, MeasurableSet s → |μ.real s - ν.real s| ≤ C)
    (S : Set B) (mS : MeasurableSet S) :
    |((μ.prod κ).map emit).real S - ((ν.prod κ).map emit).real S| ≤ C := by
  let E := emit ⁻¹' S
  have hE : MeasurableSet E := mS.preimage me
  let f (p : Ω × Z) : ℝ := E.indicator 1 p
  have I (η : Measure Ω) [IsProbabilityMeasure η] : Integrable f (η.prod κ) :=
    (integrable_const (μ:=η.prod κ) (1:ℝ)).indicator hE
  have hs (z : Z) : MeasurableSet ((fun x : Ω => (x,z)) ⁻¹' E) :=
    hE.preimage (measurable_id.prodMk measurable_const)
  have hp (η : Measure Ω) (z : Z) : (∫ x, f (x,z) ∂η) =
      η.real ((fun x : Ω => (x,z)) ⁻¹' E) := by
    change (∫ x, ((fun x : Ω => (x,z)) ⁻¹' E).indicator 1 x ∂η) = _
    exact integral_indicator_one (hs z)
  rw [map_measureReal_apply me mS,map_measureReal_apply me mS]
  change |(μ.prod κ).real E -(ν.prod κ).real E| ≤ C
  rw [← integral_indicator_one hE, ← integral_indicator_one hE]
  rw [show (∫ p, E.indicator (1:Ω×Z→ℝ) p ∂μ.prod κ) = _ from integral_prod_symm f (I μ),
      show (∫ p, E.indicator (1:Ω×Z→ℝ) p ∂ν.prod κ) = _ from integral_prod_symm f (I ν)]
  rw [← integral_sub (I μ).integral_prod_right (I ν).integral_prod_right]
  refine abs_integral_le_integral_abs.trans ?_
  have hM := integral_mono ((I μ).integral_prod_right.sub (I ν).integral_prod_right).abs
    (integrable_const (μ:=κ) C)
    (fun z => by
      change |(∫ x, f (x,z) ∂μ) - (∫ x, f (x,z) ∂ν)| ≤ C
      rw [hp,hp]
      exact hb _ (hs z))
  simpa using hM

end RareMaskDensity

namespace RareMaskDensity
variable {ι Y : Type*} [Fintype ι] [MeasurableSpace Y]

def overwrite (b : ι → Bool) (z : (ι → Y) × (ι → Y)) : ι → Y :=
  fun i => letter (b i) (z.1 i,z.2 i)

omit [Fintype ι] in
theorem overwrite_measurable (b : ι → Bool) :
    Measurable (overwrite (Y:=Y) b) :=
  Measurable.of_eval (fun i => (letter_measurable (b i)).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)))

/-- The actual strips-first runtime rule has exactly the conditional raw
law of the OR of the two masks, even on overlapping sites. -/
theorem overwrite_mask_union (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (bS bI : ι → Bool) :
    (((Measure.pi (fun _ : ι => μ.prod ν)).map (mask bS)).prod
      (Measure.pi (fun _ : ι => ν))).map (overwrite bI) =
      (Measure.pi (fun _ : ι => μ.prod ν)).map (mask (fun i => bI i || bS i)) := by
  let M (b : ι → Bool) : Measure (ι → Y) :=
    (Measure.pi (fun _ : ι => μ.prod ν)).map (mask b)
  let τ (b : ι → Bool) (i : ι) := _root_.cond (b i) ν μ
  have p (b : ι → Bool) (i : ι) : IsProbabilityMeasure (τ b i) := by
    cases h : b i
    · simpa [τ,h] using (inferInstance : IsProbabilityMeasure μ)
    · simpa [τ,h] using (inferInstance : IsProbabilityMeasure ν)
  have hM (b : ι → Bool) : M b = Measure.pi (τ b) := by
    let w (i : ι) : IsProbabilityMeasure ((μ.prod ν).map (letter (b i))) := by
      rw [letter_map]
      exact p b i
    unfold M
    rw [show (Measure.pi (fun _ : ι => μ.prod ν)).map (mask b) =
      Measure.pi (fun i => (μ.prod ν).map (letter (b i))) from
      Measure.pi_map_pi (fun i => (letter_measurable (b i)).aemeasurable)]
    simp_rw [letter_map]
    rfl
  change ((M bS).prod _).map (overwrite bI) = M _
  rw [hM,hM]
  let pS (i : ι) := p bS i
  let e := MeasurableEquiv.arrowProdEquivProdArrow Y Y ι
  have he := (measurePreserving_arrowProdEquivProdArrow Y Y ι (τ bS) (fun _ => ν)).map_eq
  rw [← he, Measure.map_map (overwrite_measurable bI) e.measurable]
  change (Measure.pi (fun i => (τ bS i).prod ν)).map (mask bI) = _
  let w (i : ι) : IsProbabilityMeasure (((τ bS i).prod ν).map (letter (bI i))) := by
    rw [letter_map]
    cases h : bI i
    · simpa [h] using p bS i
    · simpa [h] using (inferInstance : IsProbabilityMeasure ν)
  rw [show (Measure.pi (fun i => (τ bS i).prod ν)).map (mask bI) =
    Measure.pi (fun i => ((τ bS i).prod ν).map (letter (bI i))) from
      Measure.pi_map_pi (fun i => (letter_measurable (bI i)).aemeasurable)]
  congr 1
  funext i
  rw [letter_map]
  cases h : bI i <;> simp [h,τ]
end RareMaskDensity

namespace RareMaskDensity
open Function
variable {ι Y Ω Ξ : Type*} [Fintype ι] [MeasurableSpace Y]
  [MeasurableSpace Ω] [MeasurableSpace Ξ]

omit [Fintype ι] in
theorem mask_random_measurable {A : Type*} [MeasurableSpace A]
    (b : A → ι → Bool) (mb : ∀ i, Measurable (fun x => b x i)) :
    Measurable (fun z : A × (ι → Y × Y) => mask (b z.1) z.2) := by
  apply Measurable.of_eval
  intro i
  have h : Measurable (fun z : Bool × (Y × Y) => letter z.1 z.2) :=
    measurable_from_prod_countable_right letter_measurable
  exact h.comp (((mb i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))

omit [Fintype ι] in
theorem overwrite_random_measurable {A : Type*} [MeasurableSpace A]
    (b : A → ι → Bool) (mb : ∀ i, Measurable (fun x => b x i)) :
    Measurable (fun z : (ι → Y) × (A × (ι → Y)) =>
      overwrite (b z.2.1) (z.1,z.2.2)) := by
  apply Measurable.of_eval
  intro i
  have h : Measurable (fun z : Bool × (Y×Y) => letter z.1 z.2) :=
    measurable_from_prod_countable_right letter_measurable
  exact h.comp (((mb i).comp (measurable_fst.comp measurable_snd)).prodMk
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))

/-- Raw independent strip and interior mask banks can be sampled in order:
first draw the strip-rendered word, then apply the same independent
interior kernel. No conditioning on the realized latent masks in the final law. -/
theorem overwrite_random_union (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (σ : Measure Ω) (π : Measure Ξ) [IsProbabilityMeasure σ] [IsProbabilityMeasure π]
    (s : Ω → ι → Bool) (b : Ξ → ι → Bool)
    (ms : ∀ i, Measurable (fun ω => s ω i)) (mb : ∀ i, Measurable (fun ξ => b ξ i)) :
    let M := Measure.pi (fun _ : ι => μ.prod ν)
    let N := Measure.pi (fun _ : ι => ν)
    let strip := (σ.prod M).map (fun z => mask (s z.1) z.2)
    (strip.prod (π.prod N)).map (fun z => overwrite (b z.2.1) (z.1,z.2.2)) =
      ((σ.prod π).prod M).map (fun z => mask (fun i => b z.1.2 i || s z.1.1 i) z.2) := by
  let M := Measure.pi (fun _ : ι => μ.prod ν)
  let N := Measure.pi (fun _ : ι => ν)
  let sp (x : Ω × (ι → Y×Y)) := mask (s x.1) x.2
  let out (x : (ι → Y) × (Ξ × (ι → Y))) := overwrite (b x.2.1) (x.1,x.2.2)
  let raw (x : (Ω × Ξ) × (ι → Y×Y)) := mask (fun i => b x.1.2 i || s x.1.1 i) x.2
  have msp : Measurable sp := mask_random_measurable s ms
  have mout : Measurable out := overwrite_random_measurable b mb
  have mraw : Measurable raw := mask_random_measurable (fun z : Ω × Ξ => fun i => b z.2 i || s z.1 i)
    (fun i => (Measurable.of_discrete (f := fun x : Bool×Bool => x.1 || x.2)).comp
      (((mb i).comp measurable_snd).prodMk ((ms i).comp measurable_fst)))
  have hsamp (ω : Ω) (ξ : Ξ) (S : Set (ι → Y)) (hS : MeasurableSet S) :
      (∫⁻ t, N ((fun w => overwrite (b ξ) (mask (s ω) t,w)) ⁻¹' S) ∂M) =
        M ((mask (fun i => b ξ i || s ω i)) ⁻¹' S) := by
    have he := congrArg (fun η : Measure (ι → Y) => η S) (overwrite_mask_union μ ν (s ω) (b ξ))
    have hmp : Measurable (mask (Y:=Y) (s ω)) := mask_measurable _
    rw [Measure.map_apply (overwrite_measurable _) hS,Measure.map_apply (mask_measurable _) hS,
      Measure.prod_apply (hS.preimage (overwrite_measurable _)),lintegral_map] at he
    · exact he
    · exact measurable_measure_prodMk_left (hS.preimage (overwrite_measurable _))
    · exact hmp
  change (((σ.prod M).map sp).prod (π.prod N)).map out = ((σ.prod π).prod M).map raw
  have hp := Measure.map_prod_map (σ.prod M) (π.prod N) msp (measurable_id (α:=Ξ × (ι → Y)))
  rw [Measure.map_id] at hp
  rw [hp]
  ext S hS
  have hml : Measurable (out ∘ Prod.map sp id) := mout.comp (msp.prodMap measurable_id)
  rw [Measure.map_map mout (msp.prodMap measurable_id), Measure.map_apply hml hS, Measure.map_apply mraw hS,
    Measure.prod_apply (hS.preimage hml), Measure.prod_apply (hS.preimage mraw)]
  rw [lintegral_prod _ (measurable_measure_prodMk_left (hS.preimage hml)).aemeasurable,
    lintegral_prod _ (measurable_measure_prodMk_left (hS.preimage mraw)).aemeasurable]
  apply lintegral_congr
  intro ω
  have hAux (t : ι → Y×Y) : Measurable (fun x : Ξ × (ι → Y) =>
      overwrite (b x.1) (mask (s ω) t,x.2)) :=
    mout.comp (measurable_const.prodMk measurable_id)
  have hflat (t : ι → Y×Y) :
      (π.prod N) ((fun x : Ξ × (ι → Y) => overwrite (b x.1) (mask (s ω) t,x.2)) ⁻¹' S)
      = ∫⁻ ξ, N ((fun w => overwrite (b ξ) (mask (s ω) t,w)) ⁻¹' S) ∂π :=
    Measure.prod_apply (hS.preimage (hAux t))
  change (∫⁻ t, (π.prod N) ((fun x : Ξ × (ι → Y) =>
    overwrite (b x.1) (mask (s ω) t,x.2)) ⁻¹' S) ∂M) = _
  simp_rw [hflat]
  have hswap : AEMeasurable (Function.uncurry (fun (t : ι → Y×Y) (ξ : Ξ) =>
      N ((fun w => overwrite (b ξ) (mask (s ω) t,w)) ⁻¹' S))) (M.prod π) := by
    apply Measurable.aemeasurable
    have hf : Measurable (fun z : ((ι → Y×Y) × Ξ) × (ι → Y) =>
      overwrite (b z.1.2) (mask (s ω) z.1.1,z.2)) :=
      mout.comp (((mask_measurable _).comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact measurable_measure_prodMk_left (hS.preimage hf)
  change (∫⁻ t, ∫⁻ ξ, N ((fun w => overwrite (b ξ) (mask (s ω) t,w)) ⁻¹' S) ∂π ∂M) =
      ∫⁻ ξ, M ((mask (fun i => b ξ i || s ω i)) ⁻¹' S) ∂π
  rw [lintegral_lintegral_swap hswap]
  exact lintegral_congr (fun ξ => hsamp ω ξ S hS)
end RareMaskDensity

namespace RareMaskDensity
variable {ι Y Ω Ξ : Type*} [Fintype ι] [MeasurableSpace Y]
  [MeasurableSpace Ω] [MeasurableSpace Ξ]

noncomputable def rendered {A : Type*} [MeasurableSpace A] (μ ν : Measure Y) (ρ : Measure A)
    (b : A → ι → Bool) : Measure (ι → Y) :=
  (ρ.prod (Measure.pi (fun _ : ι => μ.prod ν))).map (fun z => mask (b z.1) z.2)

/-- Discarding the strip law's statistical signal does not charge the
probability that a strip visit occurred. Only the raw strip-law discrepancy
is charged, because the same interior kernel is applied to both laws. -/
theorem strip_comparison_survives_interior (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (σ : Measure Ω) (π : Measure Ξ) [IsProbabilityMeasure σ] [IsProbabilityMeasure π]
    (s s' : Ω → ι → Bool) (b : Ξ → ι → Bool)
    (ms : ∀ i, Measurable (fun ω => s ω i)) (ms' : ∀ i, Measurable (fun ω => s' ω i))
    (mb : ∀ i, Measurable (fun ξ => b ξ i)) (C : ℝ)
    (hb : ∀ T : Set (ι → Y), MeasurableSet T →
      |(rendered μ ν σ s).real T - (rendered μ ν σ s').real T| ≤ C)
    (S : Set (ι → Y)) (mS : MeasurableSet S) :
    |(rendered μ ν (σ.prod π) (fun z i => b z.2 i || s z.1 i)).real S -
      (rendered μ ν (σ.prod π) (fun z i => b z.2 i || s' z.1 i)).real S| ≤ C := by
  let K := π.prod (Measure.pi (fun _ : ι => ν))
  let emit (z : (ι → Y) × (Ξ × (ι → Y))) := overwrite (b z.2.1) (z.1,z.2.2)
  let hp : IsProbabilityMeasure (rendered μ ν σ s) :=
    by unfold rendered; infer_instance
  let hp' : IsProbabilityMeasure (rendered μ ν σ s') :=
    by unfold rendered; infer_instance
  have hS1 : ((rendered μ ν σ s).prod K).map emit =
      rendered μ ν (σ.prod π) (fun z i => b z.2 i || s z.1 i) :=
    overwrite_random_union μ ν σ π s b ms mb
  have hS2 : ((rendered μ ν σ s').prod K).map emit =
      rendered μ ν (σ.prod π) (fun z i => b z.2 i || s' z.1 i) :=
    overwrite_random_union μ ν σ π s' b ms' mb
  rw [← hS1,← hS2]
  exact common_kernel_contract _ _ K emit (overwrite_random_measurable b mb) C hb S mS
end RareMaskDensity
