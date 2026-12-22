module

public import ExcursionPhysicalLambda
public import ExcursionPhysicalCorrector
public import ExcursionIntegerRoot
public import ExcursionUniformRemainder
public import ExcursionAnalyticB

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.Operator
noncomputable section
open Classical
namespace ExcursionPhysicalInteger
open ExcursionNonlinearStationary ExcursionManuscriptCoupling ExcursionPhysicalCorrector
open ExcursionTaylorBridge ExcursionPerpetuityAtRoot ExcursionStationaryApproximation

theorem shifted_stationary_residual {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (n : ℕ) (hki : Integrable (fun x => (A 0 x)^((n+1:ℕ):ℝ)) μ)
    (hroot : (∫ x, (A 0 x)^((n+1:ℕ):ℝ) ∂μ) = 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ExcursionPhysicalLambda.stationaryRate μ A t - B μ (A 0) n t =
      ∫ x, R μ (A 0) n t (stationaryY A t x) ∂μ := by
  let Y := stationaryY A t
  let Z := fun x => step t (A 0 x) (Y x)
  let P := H μ (A 0) n t
  let L := fun y : ℝ => Real.log (1+y)
  have hk : 0 < ((n+1:ℕ):ℝ) := by positivity
  have mY : Measurable Y := limit_measurable ht (fun i => A (i+1))
    (fun i => hA (i+1)) (fun i => ha (i+1))
  have mP : Measurable P := by
    unfold P H corrector
    fun_prop
  have mL : Measurable L := Real.measurable_log.comp (measurable_const.add measurable_id)
  have mZ : Measurable Z := ((hA 0).mul (measurable_const.add mY)).div (measurable_const.add mY)
  have hZmap : Measure.map Z μ = Measure.map Y μ := stationary_nonlinear_distribution μ ht A hA ha hi hd
  have hZeq : Z = fun x => limit t (fun i => A i x) := by
    funext x
    exact (limit_eq_step ht _ (fun i => ha i x)).symm
  have zN (x) : 0 ≤ Z x := hZeq.symm ▸ limit_nonneg ht (fun i => A i x) (fun i => ha i x)
  have zLe (x) : Z x ≤ A 0 x := by
    rw [hZeq]
    apply ciSup_le
    intro i
    exact pull_le_head ht i _ (fun i => ha i x)
  have hPN : Integrable (P ∘ Z) μ := by
    unfold P H corrector
    apply Integrable.neg
    refine integrable_finsetSum (f := fun j : Fin n => fun x =>
      analyticCandidate n (moments μ (A 0)) (-t) j * (-Z x)^(j.val+1)) Finset.univ ?_
    intro j _
    let p : ℝ := ((j.val+1:ℕ):ℝ)
    have hp : 0 < p := by dsimp [p]; positivity
    have hpk : p < ((n+1:ℕ):ℝ) := by
      dsimp only [p]
      exact_mod_cast Nat.succ_lt_succ j.isLt
    have hSj := (ExcursionStrictMoment.subroot (A 0) (hA 0) (ha 0) hnot hp hpk hki hroot).1
    apply Integrable.const_mul
    refine hSj.mono' ((mZ.neg.pow_const _).aestronglyMeasurable) ?_
    filter_upwards with x
    change ‖(-Z x)^(j.val+1)‖ ≤ (A 0 x)^p
    rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_of_nonneg (zN x), Real.rpow_natCast]
    exact pow_le_pow_left₀ (zN x) (zLe x) _
  have hPY : Integrable (P ∘ Y) μ := by
    apply (integrable_map_measure mP.aestronglyMeasurable mY.aemeasurable).mp
    rw [← hZmap]
    exact (integrable_map_measure mP.aestronglyMeasurable mZ.aemeasurable).mpr hPN
  have hLog : Integrable (L ∘ Y) μ := by
    let p := ((n+1:ℕ):ℝ)/2
    have hp : 0 < p := half_pos hk
    have hpk : p < ((n+1:ℕ):ℝ) := half_lt_self hk
    have hsub := (ExcursionStrictMoment.subroot (A 0) (hA 0) (ha 0) hnot hp hpk hki hroot).1
    have hLogA := ExcursionTerminalCorrection.log_integrable_of_power μ (A 0) (hA 0) (ha 0) hp hsub
    have hLZ : Integrable (L ∘ Z) μ := hLogA.mono' (mL.comp mZ).aestronglyMeasurable
      (ae_of_all _ fun x => by
        change ‖Real.log (1+Z x)‖ ≤ _
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by linarith [zN x]))]
        exact Real.log_le_log (by linarith [zN x]) (by linarith [zLe x]))
    apply (integrable_map_measure mL.aestronglyMeasurable mY.aemeasurable).mp
    rw [← hZmap]
    exact (integrable_map_measure mL.aestronglyMeasurable mZ.aemeasurable).mpr hLZ
  let f : ℝ × ℝ → ℝ := fun z => P (step t z.2 z.1)
  have mf : Measurable f := mP.comp ((measurable_snd.mul (measurable_const.add measurable_fst)).div
    (measurable_const.add measurable_fst))
  have hpair : Measurable (fun x => (Y x,A 0 x)) := mY.prodMk (hA 0)
  have hind := head_independent_nonlinear_tail μ ht A hA ha hi
  have hprod := IndepFun.map_prod_eq_prod_map_map mY.aemeasurable (hA 0).aemeasurable hind.symm
  have : IsProbabilityMeasure (Measure.map Y μ) := by
    constructor
    rw [Measure.map_apply mY MeasurableSet.univ, preimage_univ,measure_univ]
  have : IsProbabilityMeasure (Measure.map (A 0) μ) := by
    constructor
    rw [Measure.map_apply (hA 0) MeasurableSet.univ, preimage_univ,measure_univ]
  have hfI : Integrable f ((Measure.map Y μ).prod (Measure.map (A 0) μ)) := by
    rw [← hprod]
    exact (integrable_map_measure mf.aestronglyMeasurable hpair.aemeasurable).mpr hPN
  let Zbar := fun x => ∫ ω, P (step t (A 0 ω) (Y x)) ∂μ
  have hZi : Integrable Zbar μ := by
    have h := (integrable_map_measure hfI.integral_prod_left.aestronglyMeasurable mY.aemeasurable).mp
      hfI.integral_prod_left
    convert h using 1
    ext x
    change _ = ∫ a, f (Y x,a) ∂(Measure.map (A 0) μ)
    exact (integral_map (hA 0).aemeasurable (show AEStronglyMeasurable
      (fun a => f (Y x,a)) (Measure.map (A 0) μ) from
      (mf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).symm
  have hZbar : (∫ x, Zbar x ∂μ) = ∫ x, P (Y x) ∂μ := by
    have h := fresh_corrector_integral μ ht A hA ha hi hd P mP hPY
    change (∫ y, (∫ a, P (step t a y) ∂(Measure.map (A 0) μ)) ∂(Measure.map Y μ)) = _ at h
    rw [integral_map mY.aemeasurable hfI.integral_prod_left.aestronglyMeasurable] at h
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) h
    unfold Zbar
    exact (integral_map (hA 0).aemeasurable (show AEStronglyMeasurable
      (fun a => f (Y x,a)) (Measure.map (A 0) μ) from
      (mf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).symm
  have hR (x : Ω) : R μ (A 0) n t (Y x) = L (Y x) + Zbar x - P (Y x) - B μ (A 0) n t := by
    unfold Zbar R L P step
    simp only [mul_div_assoc]
  change (∫ x, L (Y x) ∂μ) - B μ (A 0) n t = ∫ x, R μ (A 0) n t (Y x) ∂μ
  simp only [hR]
  have h1 := integral_sub ((hLog.add hZi).sub hPY) (integrable_const (μ := μ) (B μ (A 0) n t))
  have h2 := integral_sub (hLog.add hZi) hPY
  have h3 := integral_add hLog hZi
  simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply] at h1 h2 h3
  rw [h1,h2,h3,hZbar]
  simp

theorem physical_residual_eq_centered {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a : Ω → ℝ) (n : ℕ) (t : ℝ) :
    R μ a n t = centeredOrigResidual μ a n (analyticCandidate n (moments μ a) (-t)) t := by
  funext y
  unfold R B centeredOrigResidual rawOrigResidual H origCorrector
  simp [corrector]

theorem actual_integer_stationary_coefficient {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (n : ℕ) (hki : Integrable (fun x => (A 0 x)^((n+1:ℕ):ℝ)) μ)
    (hroot : (∫ x, (A 0 x)^((n+1:ℕ):ℝ) ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c)) :
    let k : ℝ := ((n+1:ℕ):ℝ)
    let Δ := ∫ x, ExcursionIncrement.inc k (perpetuity A x-1) ∂μ
    let L := fun x => (A 0 x)^k * Real.log (A 0 x)
    Tendsto (fun t => (ExcursionPhysicalLambda.stationaryRate μ A t - B μ (A 0) n t) /
      (t^k*Real.log t⁻¹)) (𝓝[>] 0)
      (𝓝 (if Integrable L μ then (-1:ℝ)^n * Δ^2 / (k * ∫ x, L x ∂μ) else 0)) := by
  dsimp only
  let k : ℝ := ((n+1:ℕ):ℝ)
  let Δ := ∫ x, ExcursionIncrement.inc k (perpetuity A x-1) ∂μ
  let L := fun x => (A 0 x)^k * Real.log (A 0 x)
  let R' := R μ (A 0) n
  let a := fun t => jet (R' t) (n+1)
  have hk : 0 < k := by dsimp [k]; positivity
  have hlower (j : Fin n) := ExcursionStrictMoment.subroot (A 0) (hA 0) (ha 0) hnot
    (p := ((j.val+1:ℕ):ℝ)) (by positivity)
    (show ((j.val+1:ℕ):ℝ) < k by
      dsimp only [k]
      exact_mod_cast Nat.succ_lt_succ j.isLt) hki hroot
  have hI (j : Fin n) : Integrable (fun x => (A 0 x)^(j.val+1)) μ := by
    simpa only [Real.rpow_natCast] using (hlower j).1
  have hm (j : Fin n) : moments μ (A 0) j.val ≠ 1 := by
    apply ne_of_lt
    simpa only [moments,Real.rpow_natCast] using (hlower j).2
  have mR (t : ℝ) : Measurable (R' t) := by
    dsimp only [R']
    rw [funext (ExcursionUniformRemainder.original_rational_form μ (A 0) n hI t)]
    apply Measurable.sub
    · apply Measurable.add (Real.measurable_log.comp (measurable_const.add measurable_id))
      refine Finset.measurable_sum (M := ℝ) (Finset.univ : Finset (Fin n)) (fun j _ => ?_)
      fun_prop
    · exact measurable_const
  have hAc : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 (a 0)) :=
    (ExcursionUniformRemainder.actual_integer_coefficient_continuous μ (A 0) n hI hm).tendsto.mono_left
      nhdsWithin_le_nhds
  obtain ⟨M₁,hM₁,hnear⟩ := ExcursionUniformRemainder.actual_integer_remainder μ (A 0) n hI hm
  obtain ⟨M₂,hM₂,hfar⟩ := ExcursionUniformRemainder.actual_far_tail_bound μ (A 0) n hI hm
  let M := max M₁ M₂
  have hMn : 0 ≤ M := hM₁.trans (le_max_left _ _)
  have hne : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ Icc (0:ℝ) 1,
      |R' t y - a t * y^(n+1)| ≤ M*y^(n+2) := by
    filter_upwards [hnear.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with t ht y hy
    exact (ht y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hy.1 _))
  have hfa : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y > 1, |R' t y| ≤ M*(1+y^n+Real.log (1+y)) := by
    filter_upwards [hfar.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with t ht y hy
    exact (ht y hy.le).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (by positivity) (Real.log_nonneg (by linarith))))
  have hRes := ExcursionIntegerResidual.actual_residual_limit μ A hA ha hi hd hnot
    hki hroot hna R' mR a hMn hAc hne hfa
  have hJet := (ExcursionIntegerRoot.actual_iid_resonance A hA ha hi hd hnot n
    (by simpa only [Real.rpow_natCast] using hki)
    (by simpa only [Real.rpow_natCast] using hroot)).2.2.2.2.1
  have hJet' : a 0 = (-1:ℝ)^n * (Δ/k) := by
    unfold a R'
    rw [physical_residual_eq_centered,neg_zero]
    simpa only [k,Δ,ExcursionIncrement.inc,Real.rpow_natCast] using hJet
  have hEq : a 0 * (k * (if Integrable L μ then Δ/(k * ∫ x, L x ∂μ) else 0)) =
      if Integrable L μ then (-1:ℝ)^n*Δ^2/(k * ∫ x, L x ∂μ) else 0 := by
    rw [hJet']
    split_ifs
    · by_cases hz : (∫ x, L x ∂μ) = 0
      · simp [hz]
      · field_simp [hk.ne', hz]
    · simp
  change Tendsto _ _ (𝓝 ((if Integrable L μ then (-1:ℝ)^n*Δ^2/(k * ∫ x, L x ∂μ) else 0)))
  rw [← hEq]
  change Tendsto _ _ (𝓝 _) at hRes
  apply hRes.congr'
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Icc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t h₀ h₁
    exact ⟨h₀.le,h₁.le⟩
  filter_upwards [hw] with t ht
  exact congrArg (· / (t^k*Real.log t⁻¹))
    (shifted_stationary_residual μ A hA ha hi hd hnot n hki hroot ht).symm

theorem actual_integer_lyapunov {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (n : ℕ) (hki : Integrable (fun x => (A 0 x)^((n+1:ℕ):ℝ)) μ)
    (hroot : (∫ x, (A 0 x)^((n+1:ℕ):ℝ) ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c)) :
    let k : ℝ := ((n+1:ℕ):ℝ)
    let Δ := ∫ x, ExcursionIncrement.inc k (perpetuity A x-1) ∂μ
    let L := fun x => (A 0 x)^k * Real.log (A 0 x)
    let P := fun t => ∑ j ∈ Finset.range n, jet (B μ (A 0) n) (j+1)*t^(j+1)
    (∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ x ∂μ,
      Tendsto (fun m => ExcursionTerminalCorrection.growth (Real.sqrt t) (fun i => A i x) m)
        atTop (𝓝 (ExcursionPhysicalLambda.stationaryRate μ A t))) ∧
    Tendsto (fun t => (ExcursionPhysicalLambda.stationaryRate μ A t - P t) /
      (t^k*Real.log t⁻¹)) (𝓝[>] 0)
      (𝓝 (if Integrable L μ then (-1:ℝ)^n * Δ^2 / (k * ∫ x, L x ∂μ) else 0)) := by
  dsimp only
  let k : ℝ := ((n+1:ℕ):ℝ)
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨fun t ht => ExcursionPhysicalLambda.actual_top_lyapunov μ A hA ha hi hd hnot hk hki hroot ht, ?_⟩
  have hlower (j : Fin n) := ExcursionStrictMoment.subroot (A 0) (hA 0) (ha 0) hnot
    (p := ((j.val+1:ℕ):ℝ)) (by positivity)
    (show ((j.val+1:ℕ):ℝ) < k by
      dsimp only [k]
      exact_mod_cast Nat.succ_lt_succ j.isLt) hki hroot
  have hI (j : Fin n) : Integrable (fun x => (A 0 x)^(j.val+1)) μ := by
    simpa only [Real.rpow_natCast] using (hlower j).1
  have hm (j : Fin n) : moments μ (A 0) j.val ≠ 1 := by
    apply ne_of_lt
    simpa only [moments,Real.rpow_natCast] using (hlower j).2
  obtain ⟨C,_,hC⟩ := ExcursionAnalyticB.actual_B_regular_remainder μ (A 0) n hI hm
  have hC' := hC.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self : 𝓝[>] (0:ℝ) ≤ 𝓝[≥] 0)
  apply ExcursionIntegerResidual.transfer_log_limit_abs
    (fun t => ExcursionPhysicalLambda.stationaryRate μ A t - B μ (A 0) n t)
    _ (actual_integer_stationary_coefficient μ A hA ha hi hd hnot n hki hroot hna) (K := C)
  filter_upwards [hC'] with t ht
  rw [← ExcursionAnalyticB.physical_P_positive_degrees μ (A 0) n hI t,
    show ∀ b c d : ℝ, b-c-(b-d)=d-c by intros; ring, abs_sub_comm, Real.rpow_natCast]
  exact ht

end ExcursionPhysicalInteger
end
