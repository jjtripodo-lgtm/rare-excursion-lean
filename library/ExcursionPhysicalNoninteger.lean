module

public import ExcursionPhysicalInteger

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.Operator
noncomputable section
open Classical
namespace ExcursionPhysicalNoninteger
open ExcursionNonlinearStationary ExcursionManuscriptCoupling ExcursionPhysicalCorrector
open ExcursionTaylorBridge ExcursionPerpetuityAtRoot ExcursionStationaryApproximation

theorem shifted_stationary_residual {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (n : ℕ) {k : ℝ} (hk : 0 < k) (hnk : (n:ℝ) < k)
    (hki : Integrable (fun x => (A 0 x)^k) μ)
    (hroot : (∫ x, (A 0 x)^k ∂μ) = 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ExcursionPhysicalLambda.stationaryRate μ A t - B μ (A 0) n t =
      ∫ x, R μ (A 0) n t (stationaryY A t x) ∂μ := by
  let Y := stationaryY A t
  let Z := fun x => step t (A 0 x) (Y x)
  let P := H μ (A 0) n t
  let L := fun y : ℝ => Real.log (1+y)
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
    have hpk : p < k := lt_of_le_of_lt (by
      dsimp only [p]
      exact_mod_cast j.isLt) hnk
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
    let p := k/2
    have hp : 0 < p := half_pos hk
    have hpk : p < k := half_lt_self hk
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



theorem stationary_to_actual_lyapunov {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (n : ℕ) {k : ℝ} (hk : 0 < k) (hlo : (n:ℝ) < k) (hhi : k < (n:ℝ)+1)
    (hki : Integrable (fun x => (A 0 x)^k) μ)
    (hroot : (∫ x, (A 0 x)^k ∂μ) = 1)
    (c : ℝ)
    (hRes : Tendsto (fun t => (∫ x, R μ (A 0) n t (stationaryY A t x) ∂μ) /
      t^k) (𝓝[>] 0) (𝓝 c)) :
    let P := fun t => ∑ j ∈ Finset.range n, jet (B μ (A 0) n) (j+1)*t^(j+1)
    (∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ x ∂μ,
      Tendsto (fun m => ExcursionTerminalCorrection.growth (Real.sqrt t) (fun i => A i x) m)
        atTop (𝓝 (ExcursionPhysicalLambda.stationaryRate μ A t))) ∧
    Tendsto (fun t => (ExcursionPhysicalLambda.stationaryRate μ A t - P t) / t^k)
      (𝓝[>] 0) (𝓝 c) := by
  dsimp only
  refine ⟨fun t ht => ExcursionPhysicalLambda.actual_top_lyapunov μ A hA ha hi hd hnot hk hki hroot ht, ?_⟩
  have hlower (j : Fin n) := ExcursionStrictMoment.subroot (A 0) (hA 0) (ha 0) hnot
    (p := ((j.val+1:ℕ):ℝ)) (by positivity)
    (lt_of_le_of_lt (by exact_mod_cast j.isLt) hlo) hki hroot
  have hI (j : Fin n) : Integrable (fun x => (A 0 x)^(j.val+1)) μ := by
    simpa only [Real.rpow_natCast] using (hlower j).1
  have hm (j : Fin n) : moments μ (A 0) j.val ≠ 1 := by
    apply ne_of_lt
    simpa only [moments,Real.rpow_natCast] using (hlower j).2
  let P := fun t => ∑ j ∈ Finset.range n, jet (B μ (A 0) n) (j+1)*t^(j+1)
  change Tendsto (fun t => (ExcursionPhysicalLambda.stationaryRate μ A t - P t) / t^k)
    (𝓝[>] 0) (𝓝 c)
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t h0 h1
    exact ⟨h0,h1.le⟩
  have hStat : Tendsto (fun t => (ExcursionPhysicalLambda.stationaryRate μ A t - B μ (A 0) n t) /
      t^k) (𝓝[>] 0) (𝓝 c) := by
    apply hRes.congr'
    filter_upwards [hw] with t ht
    exact congrArg (· / t^k) (shifted_stationary_residual μ A hA ha hi hd hnot n hk hlo hki hroot ⟨ht.1.le,ht.2⟩).symm
  obtain ⟨C,hC0,hC⟩ := ExcursionAnalyticB.actual_B_regular_remainder μ (A 0) n hI hm
  have hC' := hC.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self : 𝓝[>] (0:ℝ) ≤ 𝓝[≥] 0)
  have hPow : Tendsto (fun t : ℝ => C * t ^ ((n:ℝ)+1-k)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0:ℝ) ((n:ℝ)+1-k)
      (Or.inr (sub_nonneg.mpr hhi.le))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    simpa [Real.zero_rpow (sub_pos.mpr hhi).ne'] using h.const_mul C
  have hErr : Tendsto (fun t => (B μ (A 0) n t - P t) / t^k) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hPow
    filter_upwards [hw,hC'] with t ht hbt
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
    have hf := div_le_div_of_nonneg_right hbt (Real.rpow_nonneg ht.1.le k)
    unfold P
    rw [← ExcursionAnalyticB.physical_P_positive_degrees μ (A 0) n hI t]
    convert hf using 1
    rw [Real.rpow_sub ht.1, ← mul_div_assoc,Real.rpow_add ht.1,
      Real.rpow_natCast,Real.rpow_one,pow_succ]
  have hSum := hStat.add hErr
  rw [add_zero] at hSum
  apply hSum.congr
  intro t
  rw [← add_div]
  congr 1
  ring


end ExcursionPhysicalNoninteger
end
