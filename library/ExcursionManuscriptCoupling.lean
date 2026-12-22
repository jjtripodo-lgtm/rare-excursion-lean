module

public import ExcursionForcingBound
public import ExcursionIntegratedPerturbation
public import ExcursionGoldieOriginalLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace ExcursionManuscriptCoupling
open ExcursionNonlinearStationary ExcursionPerpetuityAtRoot

theorem shift_root_data {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i))
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {κ : ℝ} (hk : 0 < κ) (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1) :
    (¬ (A 1 =ᵐ[μ] fun _ => (1:ℝ))) ∧ Integrable (fun x => (A 1 x)^κ) μ ∧
      (∫ x, (A 1 x)^κ ∂μ) = 1 := by
  let f : ℝ → ℝ := fun y => y^κ
  have hf : Measurable f := (Real.continuous_rpow_const hk.le).measurable
  refine ⟨?_,?_,?_⟩
  · intro hz
    apply hnot
    have hM : Measure.map (A 0) μ = Measure.dirac 1 := by
      rw [← hd 1, Measure.map_congr hz, Measure.map_const, measure_univ, one_smul]
    have hA0 := Measure.map_apply (μ := μ) (hA 0) (measurableSet_singleton (1:ℝ))
    rw [hM, Measure.dirac_apply_of_mem (by simp)] at hA0
    exact (mem_ae_iff_prob_eq_one (μ := μ) (hA 0 (measurableSet_singleton (1:ℝ)))).2 hA0.symm
  · have h := (integrable_map_measure hf.aestronglyMeasurable (hA 0).aemeasurable).2 hki
    rw [← hd 1] at h
    exact (integrable_map_measure hf.aestronglyMeasurable (hA 1).aemeasurable).1 h
  · change (∫ x, f (A 1 x) ∂μ) = 1
    rw [← integral_map (hA 1).aemeasurable hf.aestronglyMeasurable, hd,
      integral_map (hA 0).aemeasurable hf.aestronglyMeasurable]
    exact hroot

noncomputable def tailX {Ω : Type*} (A : ℕ → Ω → ℝ) (x : Ω) : ℝ :=
  perpetuity (fun i => A (i+1)) x-1

noncomputable def stationaryY {Ω : Type*} (A : ℕ → Ω → ℝ) (t : ℝ) (x : Ω) : ℝ :=
  limit t (fun i => A (i+1) x)

theorem actual_scalar_inputs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {κ p : ℝ} (hk : 0 < κ) (hp : 0 < p) (hpk : p < κ)
    (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1) :
    Measurable (tailX A) ∧ (∀ᵐ x ∂μ, 0 ≤ tailX A x) ∧
      (∀ t ∈ Icc (0:ℝ) 1, (∀ᵐ x ∂μ, stationaryY A t x ≤ t*tailX A x) ∧
        Integrable (fun x => (t*tailX A x)^p) μ) := by
  let B : ℕ → Ω → ℝ := fun i => A (i+1)
  have hB : ∀ i, Measurable (B i) := fun i => hA (i+1)
  have hb : ∀ i x, 0 ≤ B i x := fun i x => ha (i+1) x
  have iB : iIndepFun B μ := hi.precomp (fun a b h => by omega)
  have dB : ∀ i, Measure.map (B i) μ = Measure.map (B 0) μ :=
    fun i => (hd (i+1)).trans (hd 1).symm
  obtain ⟨hnB,hkiB,hrB⟩ := shift_root_data μ A hA hd hnot hk hki hroot
  have mH : Measurable (perpetuity B) :=
    ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval hB)
  have mX : Measurable (tailX A) := mH.sub measurable_const
  have im : Integrable (fun x => (perpetuity B x)^p) μ :=
    perpetuity_integrable_rpow B hB hb iB dB hnB hp hpk hkiB hrB
  have hX : ∀ᵐ x ∂μ, 0 ≤ tailX A x := by
    filter_upwards [limit_affine_domination μ (show (1:ℝ) ∈ Icc 0 1 by simp)
      B hB hb iB dB hnB hk hkiB hrB] with x hx
    rw [one_mul] at hx
    exact (limit_nonneg (show (1:ℝ) ∈ Icc 0 1 by simp) _ (fun i => hb i x)).trans hx
  refine ⟨mX,hX,?_⟩
  intro t ht
  refine ⟨limit_affine_domination μ ht B hB hb iB dB hnB hk hkiB hrB, ?_⟩
  have hmeas : Measurable (fun x => (t * tailX A x)^p) :=
    (Real.continuous_rpow_const hp.le).measurable.comp (measurable_const.mul mX)
  refine im.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [hX] with x hx
  change ‖(t * tailX A x)^p‖ ≤ (perpetuity B x)^p
  have htx : 0 ≤ t * tailX A x := mul_nonneg ht.1 hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg htx _)]
  apply Real.rpow_le_rpow htx _ hp.le
  calc
    _ ≤ 1 * tailX A x := mul_le_mul_of_nonneg_right ht.2 hx
    _ ≤ _ := by simp only [one_mul,tailX,B]; linarith

theorem actual_tail_uniform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {κ : ℝ} (hk : 0 < κ) (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c)) :
    ∃ K : ℝ, 0 < K ∧ ∀ y > 0, (μ {x | y < tailX A x}).toReal ≤ K/y^κ := by
  let B : ℕ → Ω → ℝ := fun i => A (i+1)
  have hmA : Measurable (perpetuity A) :=
    ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval hA)
  have hmB : Measurable (perpetuity B) :=
    ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval (fun i => hA (i+1)))
  have hmap := ExcursionAffine.shift_law A hA ha hi hd hnot hk hki hroot
  obtain ⟨K,hK,h⟩ := (ExcursionRenewalEquation.iid_power_tail_and_uniform_bound
    A hA ha hi hd hnot hk hki hroot hna).2
  refine ⟨K,hK,fun y hy => ?_⟩
  have he := congrArg (fun ν : Measure ℝ => ν (Ioi (y+1))) hmap
  rw [Measure.map_apply hmA measurableSet_Ioi, Measure.map_apply hmB measurableSet_Ioi] at he
  have hAset : perpetuity A ⁻¹' Ioi (y+1) = {x | y < perpetuity A x - 1} := by
    ext x
    change y+1 < perpetuity A x ↔ y < perpetuity A x-1
    exact lt_sub_iff_add_lt.symm
  have hBset : perpetuity B ⁻¹' Ioi (y+1) = {x | y < tailX A x} := by
    ext x
    change y+1 < perpetuity B x ↔ y < perpetuity B x-1
    exact lt_sub_iff_add_lt.symm
  rw [hAset,hBset] at he
  rw [← he]
  exact h y hy


theorem coupling_from_actual_scalar {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {κ p : ℝ} (hk : 0 < κ) (hp : κ/2 < p) (hpk : p < κ)
    (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hforce : ∃ K : ℝ, ∀ t ∈ Ioc (0:ℝ) 1,
      let e := fun x => ((t+t*tailX A x)*min (t*tailX A x) 1)^p
      Integrable e μ ∧ (∫ x, e x ∂μ) ≤ K*t^κ) :
    ∃ C : ℝ, ∀ t ∈ Ioc (0:ℝ) 1,
        (∫ x, |stationaryY A t x-t*tailX A x|^p ∂μ) ≤ C*t^κ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨iA,hm⟩ := ExcursionStrictMoment.subroot (A 0) (hA 0) (ha 0) hnot hp0 hpk hki hroot
  obtain ⟨_,_,hinputs⟩ := actual_scalar_inputs μ A hA ha hi hd hnot hk hp0 hpk hki hroot
  obtain ⟨K,hK⟩ := hforce
  rcases le_total p 1 with hp1 | hp1
  · let m := ∫ x, (A 0 x)^p ∂μ
    refine ⟨(m/(1-m))*K, ?_⟩
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    obtain ⟨hY,iU⟩ := hinputs t ht'
    obtain ⟨iE,hE⟩ := hK t ht
    exact ExcursionIntegratedPerturbation.actual_uniform_absorption μ A hA ha hi hd hnot hk hki
      hroot hp0.le hp1 iA hm K t ht' hY iU iE hE
  · obtain ⟨C,hC⟩ := ExcursionIntegratedPerturbation.actual_uniform_absorption_large
      μ A hA ha hi hd hnot hk hki hroot hp1 iA hm K
    refine ⟨C*K,?_⟩
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    obtain ⟨hY,iU⟩ := hinputs t ht'
    obtain ⟨iE,hE⟩ := hK t ht
    exact hC t ht' hY iU iE hE


theorem actual_coupling_with_goldie {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {κ p : ℝ} (hk : 0 < κ) (hp : κ/2 < p) (hpk : p < κ)
    (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c))
    (scalar : ∀ K : ℝ, 0 < K → Measurable (tailX A) → (∀ᵐ x ∂μ, 0 ≤ tailX A x) →
      (∀ y > 0, (μ {x | y < tailX A x}).toReal ≤ K/y^κ) →
      ∃ M : ℝ, ∀ t ∈ Ioc (0:ℝ) 1,
        let e := fun x => ((t+t*tailX A x)*min (t*tailX A x) 1)^p
        Integrable e μ ∧ (∫ x, e x ∂μ) ≤ M*t^κ) :
    ∃ C : ℝ, ∀ t ∈ Ioc (0:ℝ) 1,
        (∫ x, |stationaryY A t x-t*tailX A x|^p ∂μ) ≤ C*t^κ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨mX,hX,_⟩ := actual_scalar_inputs μ A hA ha hi hd hnot hk hp0 hpk hki hroot
  obtain ⟨K,hK,hbound⟩ := actual_tail_uniform μ A hA ha hi hd hnot hk hki hroot hna
  exact coupling_from_actual_scalar μ A hA ha hi hd hnot hk hp hpk hki hroot (scalar K hK mX hX hbound)


theorem manuscript_lemma_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {κ p : ℝ} (hk : 0 < κ) (hp : κ/2 < p) (hpk : p < κ)
    (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c)) :
    ∃ C : ℝ, ∀ t ∈ Ioc (0:ℝ) 1,
        (∫ x, |stationaryY A t x-t*tailX A x|^p ∂μ) ≤ C*t^κ := by
  apply actual_coupling_with_goldie μ A hA ha hi hd hnot hk hp hpk hki hroot hna
  intro K hK mX hX htail
  have hp0 : 0 < p := by linarith
  have hkq : κ < 2*p := by linarith
  have hEvenTail : ∀ r > 0, μ {x | r < tailX A x} ≤ ENNReal.ofReal (K*r^(-κ)) := by
    intro r hr
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.rpow_neg hr.le, div_eq_mul_inv] using htail r hr
  refine ⟨(2:ℝ)^p*(1+K*((2*p)/(2*p-κ)+1+p/(κ-p))), ?_⟩
  intro t ht
  have mU : Measurable (fun x => t*tailX A x) := measurable_const.mul mX
  exact ExcursionForcingBound.integrated_envelope μ (tailX A) (fun x => t*tailX A x)
    mU ht.1 ht.2 hp0 hpk hkq hK.le (hX.mono (fun _ hx => mul_nonneg ht.1.le hx))
      (.of_forall (fun _ => le_rfl)) hEvenTail

end ExcursionManuscriptCoupling
