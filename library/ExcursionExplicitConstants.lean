module

public import ExcursionAllRoots
public import RareRawStationaryBlock
public import RareRegularVariance
public import RareCanonicalStrip
public import Mathlib.Probability.Moments.Variance

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory
namespace ExcursionExplicitConstants
open ExcursionAllRoots ExcursionTaylorBridge ExcursionPerpetuityAtRoot
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem first_perpetuity (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Ω → ℝ)
    (mA : ∀ i, Measurable (A i)) (hA : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A P) (hd : ∀ i, Measure.map (A i) P = Measure.map (A 0) P)
    (ha : Integrable (A 0) P) {q : ℝ} (hq : 0<q) (hq1 : q<1)
    (hm : (∫ x, A 0 x ∂P) = q) :
    Integrable (fun x => perpetuity A x-1) P ∧
      (∫ x, perpetuity A x-1 ∂P) = q/(1-q) := by
  have hmi (i : ℕ) : (∫⁻ x, ENNReal.ofReal (A i x) ∂P) = ENNReal.ofReal q := by
    rw [← lintegral_map ENNReal.measurable_ofReal (mA i), hd, lintegral_map ENNReal.measurable_ofReal (mA 0),
      ← ofReal_integral_eq_lintegral_ofReal ha (ae_of_all _ (hA 0)),hm]
  have H := RareRawStationaryBlock.single_visit_mean_one A mA hi hA q hq hq1 hmi 0
  have e (x : Ω) : RareRawStationaryBlock.Z ((1-q)/q) 0 (fun i => A i x) =
      ((1-q)/q)*(perpetuity A x-1) := by simp [RareRawStationaryBlock.Z,perpetuity]
  simp only [e] at H
  have hp := div_pos (sub_pos.mpr hq1) hq
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hp.ne') _).mp H.1,?_⟩
  rw [integral_const_mul] at H
  exact (eq_div_iff (sub_pos.mpr hq1).ne').2 (by
    have hh := H.2
    rw [div_mul_eq_mul_div,div_eq_iff hq.ne',one_mul] at hh
    simpa [mul_comm] using hh)

theorem increment_one (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Ω → ℝ) :
    (∫ x, increment A 1 x ∂P) = 1 := by
  simp [increment,ExcursionIncrement.inc]

theorem increment_two (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Ω → ℝ)
    {q : ℝ} (hq1 : q<1) (ha : Integrable (fun x => perpetuity A x-1) P)
    (hm : (∫ x, perpetuity A x-1 ∂P) = q/(1-q)) :
    (∫ x, increment A 2 x ∂P) = (1+q)/(1-q) := by
  have he (x : Ω) : increment A 2 x = 1 + 2*(perpetuity A x-1) := by
    unfold increment ExcursionIncrement.inc
    rw [Real.rpow_two,Real.rpow_two]
    ring
  simp_rw [he]
  rw [integral_add (integrable_const _) (ha.const_mul 2),integral_const_mul,hm]
  simp only [integral_const,probReal_univ,one_smul]
  field_simp [(sub_pos.mpr hq1).ne']
  ring

theorem first_regular_degree_one (m : ℕ → ℝ) :
    ExcursionActualRational.regularExpr 1 1 m = m 0/(1-m 0) := by
  unfold ExcursionActualRational.regularExpr
  rw [Fin.sum_univ_one]
  norm_num [ExcursionActualRational.masked]
  rw [explicitCoefficient]
  simp [ExcursionTaylorBridge.force,ExcursionActualRational.masked]
  ring

theorem degree_one : degree (1:ℝ) = 0 := by simp [degree]
theorem degree_two : degree (2:ℝ) = 1 := by simp [degree]
theorem integer_one : integerRoot (1:ℝ) := by norm_num [integerRoot,degree_one]
theorem integer_two : integerRoot (2:ℝ) := by norm_num [integerRoot,degree_two]

/-- Equation (κ=1) in the manuscript (the empty polynomial is eliminated). -/
theorem actual_root_one
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Ω → ℝ)
    (mA : ∀ i, Measurable (A i)) (hA : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A P) (hd : ∀ i, Measure.map (A i) P = Measure.map (A 0) P)
    (hn : ¬ (A 0 =ᵐ[P] fun _ => (1 : ℝ)))
    (hna : ∀ c : ℝ, 0<c → ¬ (∀ᵐ w ∂P, 0<A 0 w → Real.log (A 0 w) ∈ AddSubgroup.zmultiples c))
    (hI : Integrable (A 0) P) (hR : (∫ w, A 0 w ∂P) = 1)
    (hL : Integrable (fun w => A 0 w*Real.log (A 0 w)) P) :
    Tendsto (fun t => ExcursionPhysicalLambda.stationaryRate P A t/(t*Real.log t⁻¹))
      (𝓝[>] 0) (𝓝 ((∫ w, A 0 w*Real.log (A 0 w) ∂P)⁻¹)) := by
  have h := actual_all_positive_roots P A mA hA hi hd hn (κ := 1) (by norm_num)
    (by simpa only [Real.rpow_one] using hI) (by simpa only [Real.rpow_one] using hR) hna
  have hl : Integrable (logTilt A 1) P := by
    change Integrable (fun w => (A 0 w)^(1:ℝ)*Real.log (A 0 w)) P
    simpa only [Real.rpow_one] using hL
  simpa only [coefficient,ite_eq_left hl,prefactor,ite_eq_left integer_one,degree_one,pow_zero,
    increment_one,one_pow,one_mul,one_div,scale,Real.rpow_one,logTilt,polynomial,Finset.range_zero,
    Finset.sum_empty,sub_zero] using h.2.1

/-- Equation (κ=2) in the manuscript, including the explicit linear term. -/
theorem actual_root_two
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Ω → ℝ)
    (mA : ∀ i, Measurable (A i)) (hA : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A P) (hd : ∀ i, Measure.map (A i) P = Measure.map (A 0) P)
    (hn : ¬ (A 0 =ᵐ[P] fun _ => (1 : ℝ)))
    (hna : ∀ c : ℝ, 0<c → ¬ (∀ᵐ w ∂P, 0<A 0 w → Real.log (A 0 w) ∈ AddSubgroup.zmultiples c))
    (hI : Integrable (fun w => (A 0 w)^2) P) (hR : (∫ w, (A 0 w)^2 ∂P) = 1)
    (hL : Integrable (fun w => (A 0 w)^2*Real.log (A 0 w)) P) :
    let m := ∫ w, A 0 w ∂P
    Tendsto (fun t => (ExcursionPhysicalLambda.stationaryRate P A t-m/(1-m)*t)/(t^2*Real.log t⁻¹))
      (𝓝[>] 0) (𝓝 (-((1+m)/(1-m))^2/(2*∫ w, (A 0 w)^2*Real.log (A 0 w) ∂P))) := by
  have hI' : Integrable (fun w => (A 0 w)^(2:ℝ)) P := by simpa only [Real.rpow_two] using hI
  have hR' : (∫ w, (A 0 w)^(2:ℝ) ∂P) = 1 := by simpa only [Real.rpow_two] using hR
  let m := ∫ w, A 0 w ∂P
  have hmm := ExcursionStrictMoment.subroot (A 0) (mA 0) (hA 0) hn
    (p := 1) (by norm_num) (by norm_num : (1:ℝ)<2) hI' hR'
  have mI : Integrable (A 0) P := by simpa only [Real.rpow_one] using hmm.1
  have hm1 : m < 1 := by simpa only [m,Real.rpow_one] using hmm.2
  have hm0 : 0<m := by
    simpa only [m,Real.rpow_one] using ExcursionHeadlineConstants.positive_subroot P (A 0)
      (hA 0) (κ := 2) (p := 1) (by norm_num) hmm.1 hR'
  have ha := first_perpetuity P A mA hA hi hd mI hm0 hm1 rfl
  have hac := increment_two P A hm1 ha.1 ha.2
  have h := actual_all_positive_roots P A mA hA hi hd hn (κ := 2) (by norm_num) hI' hR' hna
  have hl : Integrable (logTilt A 2) P := by
    change Integrable (fun w => (A 0 w)^(2:ℝ)*Real.log (A 0 w)) P
    simpa only [Real.rpow_two] using hL
  have hj := (h.2.2.2.2.2.2 0 (by rw [degree_two]; decide)).2.2
  have hp : ∀ t, polynomial P A 2 t = m/(1-m)*t := by
    intro t
    simpa [polynomial,degree_two,first_regular_degree_one,moments,m] using
      congrArg (fun x : ℝ => x*t) (show jet (ExcursionPhysicalCorrector.B P (A 0) (degree 2)) 1 =
        ExcursionActualRational.regularExpr 1 1 (moments P (A 0)) from by
      simpa [degree_two] using hj)
  have hT := h.2.1
  simp only [coefficient,ite_eq_left hl,prefactor,ite_eq_left integer_two,degree_two,pow_one,
    neg_one_mul,scale,logTilt,Real.rpow_two,hac,hp] at hT
  simpa only [m] using hT

open RareStationaryStripBounds in
theorem critical_information_second_form {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (mr : Measurable r)
    (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    {q : ℝ} (hq : 0<q) (hq1 : q<1) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let A := multiplier q r
    let c := (1-q)/q
    let M := ∫ w, (A 0 w)^2*Real.log (A 0 w) ∂P
    let J := (∫ w, increment A 2 w ∂P)^2/(2*M)
    2*c^2*J = (1+q)^2/(q^2*M) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A := multiplier q r
  obtain ⟨mA,iA,nA,hd,hm,_⟩ := original_tape_input μ r mr hr ir h1 hq hq1
  have ia : Integrable (A 0) P :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0).integrable_comp
      (mr.const_mul q).aestronglyMeasurable).2 (ir.const_mul q)
  have e : (∫ w, A 0 w ∂P) = q := by
    have em := congrArg ENNReal.toReal (hm 0)
    rwa [← ofReal_integral_eq_lintegral_ofReal ia (ae_of_all _ (nA 0)),
      ENNReal.toReal_ofReal (integral_nonneg (nA 0)), ENNReal.toReal_ofReal hq.le] at em
  have he := first_perpetuity P A mA nA iA hd ia hq hq1 e
  change 2*((1-q)/q)^2*((∫ w, increment A 2 w ∂P)^2 /
    (2*∫ w, (A 0 w)^2*Real.log (A 0 w) ∂P)) = _
  rw [increment_two P A hq1 he.1 he.2]
  set M := ∫ w, (A 0 w)^2*Real.log (A 0 w) ∂P
  -- The algebraic identity holds even for the totalized zero denominator.
  by_cases hM : M = 0
  · simp [hM]
  · field_simp [hq.ne',(sub_pos.mpr hq1).ne',hM]

open RareStationaryStripBounds in
theorem regular_information_second_form {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (mr : Measurable r)
    (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    (ir2 : Integrable (fun y => (r y)^2) μ) {q : ℝ} (hq : 0<q) (hq1 : q<1)
    (hsub : q^2*(∫ y, (r y)^2 ∂μ)<1) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let A := multiplier q r
    let c := (1-q)/q
    let Z0 := fun w => RareRawStationaryBlock.Z c 0 (fun j => A j w)
    (∫ w, (Z0 w-1)^2 ∂P)*((1+q)/(1-q)) =
      ((∫ y, (r y)^2 ∂μ)-1)/(1-(∫ w, (A 0 w)^2 ∂P))*((1+q)/(1-q)) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A := multiplier q r
  let M := ∫ y, (r y)^2 ∂μ
  obtain ⟨mA,iA,nA,hd,hm,_⟩ := original_tape_input μ r mr hr ir h1 hq hq1
  have ia : Integrable (A 0) P :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0).integrable_comp
      (mr.const_mul q).aestronglyMeasurable).2 (ir.const_mul q)
  have e : (∫ w, A 0 w ∂P) = q := by
    have em := congrArg ENNReal.toReal (hm 0)
    rwa [← ofReal_integral_eq_lintegral_ofReal ia (ae_of_all _ (nA 0)),
      ENNReal.toReal_ofReal (integral_nonneg (nA 0)), ENNReal.toReal_ofReal hq.le] at em
  have mPres := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0
  have hs (w : ℕ → Y) : (A 0 w)^2 = q^2*(r (w 0))^2 := by simp [A,multiplier,mul_pow]
  have i2 : Integrable (fun w => (A 0 w)^2) P := by
    simp_rw [hs]
    exact ((mPres.integrable_comp (mr.pow_const 2).aestronglyMeasurable).2 ir2).const_mul _
  have e2 : (∫ w, (A 0 w)^2 ∂P) = q^2*M := by
    simp_rw [hs]
    rw [integral_const_mul]
    congr 1
    change (∫ w, (r (Function.eval 0 w))^2 ∂P) = M
    rw [← integral_map mPres.measurable.aemeasurable (mr.pow_const 2).aestronglyMeasurable,
      mPres.map_eq]
  rw [RareRegularActualDeletion.regular_variance_closed P A mA nA hd iA hq hq1
      hsub ia i2 e e2,e2]
  change ((q^2*M-q^2)/(q^2*(1-q^2*M)))*((1+q)/(1-q)) =
    ((M-1)/(1-q^2*M))*((1+q)/(1-q))
  rw [show q^2*M-q^2 = q^2*(M-1) by ring]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ hq.ne')]

open RareStationaryStripBounds in
theorem regular_variance_information_second_form {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (mr : Measurable r)
    (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    (ir2 : Integrable (fun y => (r y)^2) μ) {q : ℝ} (hq : 0<q) (hq1 : q<1)
    (hsub : q^2*(∫ y, (r y)^2 ∂μ)<1) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let A := multiplier q r
    let c := (1-q)/q
    let Z0 := fun w => RareRawStationaryBlock.Z c 0 (fun j => A j w)
    Var[Z0; P]*((1+q)/(1-q)) =
      ((∫ y, (r y)^2 ∂μ)-1)/(1-(∫ w, (A 0 w)^2 ∂P))*((1+q)/(1-q)) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A := multiplier q r
  let Z0 := fun w => RareRawStationaryBlock.Z ((1-q)/q) 0 (fun j => A j w)
  obtain ⟨mA,iA,nA,_,hm,_⟩ := original_tape_input μ r mr hr ir h1 hq hq1
  have hz : Measurable Z0 := (RareRawStationaryBlock.measurable_Z _ _).comp (Measurable.of_eval mA)
  have he : (∫ w, Z0 w ∂P) = 1 :=
    (RareRawStationaryBlock.single_visit_mean_one A mA iA nA q hq hq1 hm 0).2
  change Var[Z0;P]*_ = _
  rw [variance_eq_integral hz.aemeasurable,he]
  exact regular_information_second_form μ r mr hr ir h1 ir2 hq hq1 hsub



end
end ExcursionExplicitConstants
