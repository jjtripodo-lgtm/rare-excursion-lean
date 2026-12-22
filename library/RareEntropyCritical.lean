module

public import RareEntropyDrift
public import ExcursionPhysicalInteger

@[expose] public section

open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology Matrix
namespace RareEntropyCritical
open ExcursionTaylorBridge

theorem linear_B_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → ℝ) (hAi : Integrable A μ) {q : ℝ} (hm : (∫ w, A w ∂μ) = q)
    (hq : 0 ≤ q) (hq1 : q < 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      |ExcursionPhysicalCorrector.B μ A 1 t - q/(1-q)*t| ≤
        (q^2/(1-q)^2)*t^2 := by
  have hμ : moments μ A 0 = q := by simpa [moments] using hm
  have hn : ∀ i : Fin 1, moments μ A i.val ≠ 1 := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    change moments μ A 0 ≠ 1
    rw [hμ]
    exact hq1.ne
  have hsol := analyticCandidate_solves 1 (moments μ A) hn
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hneg.eventually hsol, self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)]
    with t ht htpos
  have htp : 0 < t := htpos
  have hh := congrFun ht (0 : Fin 1)
  have heM : correctorMatrix 1 (moments μ A) (-t) 0 0 = 1-q*(1-t) := by
    simp [correctorMatrix,matrixKernel,hμ,Finset.sum_range_succ,sub_eq_add_neg,add_comm]
  have he : (1-q*(1-t))*analyticCandidate 1 (moments μ A) (-t) 0 = 1 := by
    simpa only [Matrix.mulVec,dotProduct,Fin.sum_univ_one,heM,force,Fin.val_zero,Nat.zero_add,
      Nat.cast_one,div_one] using hh
  have hden : 0 < 1-q*(1-t) := by nlinarith only [hq1,mul_nonneg hq htp.le]
  have hcan : analyticCandidate 1 (moments μ A) (-t) 0 = 1/(1-q*(1-t)) :=
    (eq_div_iff hden.ne').2 (by simpa only [mul_comm] using he)
  have hAi' (i : Fin 1) : Integrable (fun w => A w^(i.val+1)) μ := by
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [hi] using hAi
  have hb : ExcursionPhysicalCorrector.B μ A 1 t = q*t/(1-q*(1-t)) := by
    rw [ExcursionAnalyticB.physical_B_formula μ A 1 hAi']
    simp [signedB,hμ,hcan]
    ring
  rw [hb]
  have hqpos : 0 < 1-q := sub_pos.mpr hq1
  have hdiff : q*t/(1-q*(1-t)) - q/(1-q)*t = -(q^2*t^2)/((1-q)*(1-q*(1-t))) := by
    field_simp [hden.ne',hqpos.ne']
    ring
  rw [hdiff,abs_div,abs_neg,
    abs_of_nonneg (mul_nonneg (sq_nonneg q) (sq_nonneg t)),abs_of_pos (mul_pos hqpos hden)]
  have hmden : (1-q)^2 ≤ (1-q)*(1-q*(1-t)) := by nlinarith [mul_nonneg hq htp.le]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg q) (sq_nonneg t)) (sq_pos_of_pos hqpos) hmden

theorem physical_t_right {c : ℝ} (hc : 0 < c) :
    Tendsto (fun a : ℝ => c*a/(1-a)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have H : ContinuousAt (fun a : ℝ => c*a/(1-a)) 0 :=
      ((continuousAt_const.mul continuousAt_id).div (continuousAt_const.sub continuousAt_id) (show (1:ℝ)-0 ≠ 0 by norm_num))
    simpa only [mul_zero,zero_div] using H.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s:=Ioi 0),
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with a ha ha1
    exact div_pos (mul_pos hc ha) (sub_pos.mpr ha1)

theorem critical_scale_ratio {c : ℝ} (hc : 0 < c) :
    Tendsto (fun a : ℝ => ((c*a/(1-a))^2 * Real.log (c*a/(1-a))⁻¹) /
      (a^2 * Real.log a⁻¹)) (𝓝[>] (0:ℝ)) (𝓝 (c^2)) := by
  let u := fun a : ℝ => c/(1-a)
  have hu : Tendsto u (𝓝[>] 0) (𝓝 c) := by
    have h : ContinuousAt u 0 := continuousAt_const.div
        (continuousAt_const.sub continuousAt_id) (show (1:ℝ)-0 ≠ 0 by norm_num)
    simpa [u] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hlog := (Real.continuousAt_log hc.ne').tendsto.comp hu
  have hi : Tendsto (fun a : ℝ => (Real.log a⁻¹)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))
  have h := (hu.pow 2).mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub (hlog.mul hi))
  simp only [mul_zero,sub_zero,mul_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s:=Ioi 0),
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with a ha ha1
  have ha' : 0 < a := ha
  have hu' : 0 < u a := div_pos hc (sub_pos.mpr ha1)
  have hlogp : 0 < Real.log a⁻¹ := Real.log_pos ((one_lt_inv₀ ha').2 ha1)
  change (u a)^2 * (1-Real.log (u a)*(Real.log a⁻¹)⁻¹) =
    ((c*a/(1-a))^2 * Real.log (c*a/(1-a))⁻¹)/(a^2*Real.log a⁻¹)
  rw [show c*a/(1-a) = u a*a by dsimp [u]; ring, mul_pow, mul_inv,
    Real.log_mul (inv_ne_zero hu'.ne') (inv_ne_zero ha'.ne'), Real.log_inv (u a)]
  let p := u a
  let l := Real.log a⁻¹
  have hl : l ≠ 0 := hlogp.ne'
  have hp : p ≠ 0 := hu'.ne'
  change p^2*(1-Real.log p*l⁻¹) = (p^2*a^2*(-Real.log p+l))/(a^2*l)
  field_simp [ha'.ne',hl,hp]
  ring


theorem actual_critical_reverse_rate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hAm : ∀ i, Measurable (A i)) (hAn : ∀ i w, 0 ≤ A i w)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1:ℝ)))
    (hAi : Integrable (A 0) μ) {q : ℝ} (hmean : (∫ w, A 0 w ∂μ) = q)
    (hq : 0 < q) (hq1 : q < 1)
    (hA2 : Integrable (fun w => (A 0 w)^(2:ℝ)) μ)
    (hroot : (∫ w, (A 0 w)^(2:ℝ) ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ w ∂μ, 0 < A 0 w → Real.log (A 0 w) ∈ AddSubgroup.zmultiples c))
    (hL : Integrable (fun w => (A 0 w)^(2:ℝ) * Real.log (A 0 w)) μ) :
    let Δ := ∫ w, ExcursionIncrement.inc 2 (ExcursionPerpetuityAtRoot.perpetuity A w-1) ∂μ
    let M := ∫ w, (A 0 w)^(2:ℝ) * Real.log (A 0 w) ∂μ
    let C := (1-q)/q
    let t := fun a : ℝ => RareRawHMM.parameter a q
    let d := fun a => -Real.log (1-a) -
      ExcursionPhysicalLambda.stationaryRate μ (fun i w => (1-a)⁻¹ * A i w) (t a)
    Tendsto (fun a => d a/(a^2 * Real.log a⁻¹)) (𝓝[>] (0:ℝ))
      (𝓝 (C^2 * Δ^2/(2*M))) := by
  dsimp only
  let Δ := ∫ w, ExcursionIncrement.inc 2 (ExcursionPerpetuityAtRoot.perpetuity A w-1) ∂μ
  let M := ∫ w, (A 0 w)^(2:ℝ) * Real.log (A 0 w) ∂μ
  let C := (1-q)/q
  let t := fun a : ℝ => C*a/(1-a)
  let L := ExcursionPhysicalLambda.stationaryRate μ A
  let d := fun a : ℝ => -Real.log (1-a) -
    ExcursionPhysicalLambda.stationaryRate μ (fun i w => (1-a)⁻¹ * A i w) (RareRawHMM.parameter a q)
  have hC : 0 < C := div_pos (sub_pos.mpr hq1) hq
  have ht (a : ℝ) : RareRawHMM.parameter a q = t a := by
    dsimp [RareRawHMM.parameter,t,C]
    rw [div_mul_eq_mul_div, div_div]
  have hA2' : Integrable (fun w => (A 0 w)^(((1+1:ℕ):ℝ))) μ := by simpa using hA2
  have hroot' : (∫ w, (A 0 w)^(((1+1:ℕ):ℝ)) ∂μ) = 1 := by simpa using hroot
  have hb := ExcursionPhysicalInteger.actual_integer_stationary_coefficient μ A hAm hAn hi hd hnot
    1 hA2' hroot' hna
  have hb' : Tendsto (fun s => (L s-ExcursionPhysicalCorrector.B μ (A 0) 1 s) /
      (s^(2:ℝ)*Real.log s⁻¹)) (𝓝[>] (0:ℝ)) (𝓝 (-Δ^2/(2*M))) := by
    have hL' : Integrable (fun w => A 0 w ^ (2:ℕ) * Real.log (A 0 w)) μ := by
      simpa only [show (2:ℝ)=(↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hL
    simpa [L,Δ,M,hL'] using hb
  have hbLin := linear_B_bound μ (A 0) hAi hmean hq.le hq1
  have hl := ExcursionIntegerResidual.transfer_log_limit_abs
    (fun s => L s-ExcursionPhysicalCorrector.B μ (A 0) 1 s) (fun s => L s-q/(1-q)*s) hb'
    (K := q^2/(1-q)^2) (by
      filter_upwards [hbLin] with s hs
      rw [show L s-ExcursionPhysicalCorrector.B μ (A 0) 1 s - (L s-q/(1-q)*s) =
          -(ExcursionPhysicalCorrector.B μ (A 0) 1 s-q/(1-q)*s) by ring, abs_neg]
      simpa only [show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num, Real.rpow_natCast] using hs)
  have htend := (hl.comp (physical_t_right hC)).mul (critical_scale_ratio hC)
  have hw : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), a ∈ Ioo 0 1 ∧ t a ∈ Ioo 0 1 := by
    have hI : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 1 := by
      filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
        (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with s h₁ h₂
      exact ⟨h₁,h₂⟩
    exact hI.and ((physical_t_right hC).eventually hI)
  have hc := htend.neg
  have hf : Tendsto (fun a => -(L (t a)-q/(1-q)*t a)/(a^(2:ℝ)*Real.log a⁻¹))
      (𝓝[>] (0:ℝ)) (𝓝 (C^2*Δ^2/(2*M))) := by
    rw [show C^2*Δ^2/(2*M) = -((-Δ^2/(2*M))*C^2) by ring]
    apply hc.congr'
    filter_upwards [hw] with a ha
    have hta : 0 < t a := ha.2.1
    have hlt : 0 < Real.log (t a)⁻¹ := Real.log_pos ((one_lt_inv₀ hta).2 ha.2.2)
    have hla : 0 < Real.log a⁻¹ := Real.log_pos ((one_lt_inv₀ ha.1.1).2 ha.1.2)
    dsimp only [Function.comp_apply]
    simp only [show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    change -((L (t a)-q/(1-q)*t a)/((t a)^2 * Real.log (t a)⁻¹) *
      (((t a)^2 * Real.log (t a)⁻¹)/(a^2 * Real.log a⁻¹))) =
      -(L (t a)-q/(1-q)*t a)/(a^2 * Real.log a⁻¹)
    have hcanc (x u v : ℝ) (hu : u ≠ 0) :
        -(x/u * (u/v)) = -x/v := by
      rw [div_mul_div_comm, mul_comm u v, mul_div_mul_right _ _ hu]
      exact (neg_div _ _).symm
    exact hcanc _ _ _ (mul_ne_zero (pow_ne_zero _ hta.ne') hlt.ne')
  have hr := ExcursionIntegerResidual.transfer_log_limit_abs
    (fun a => -(L (t a)-q/(1-q)*t a)) d hf (K := 6/(1-q)) (by
      filter_upwards [hw,
        (eventually_lt_nhds (show (0:ℝ)<min q ((1-q)/2) by positivity)).filter_mono nhdsWithin_le_nhds]
        with a ha hsmall
      have hAq : a ≤ q := hsmall.le.trans (min_le_left _ _)
      have hs : 2*a ≤ 1-q := by linarith [hsmall.le.trans (min_le_right q ((1-q)/2))]
      have h := RareEntropyDrift.physical_scaled_error μ A hAm hAn hi hd hAi hmean
        ha.1.1.le hq hq1 hAq hs
      change |d a + L (RareRawHMM.parameter a q) - q/(1-q)*RareRawHMM.parameter a q| ≤ _ at h
      rw [ht] at h
      rw [show -(L (t a)-q/(1-q)*t a)-d a = -(d a+L (t a)-q/(1-q)*t a) by ring,abs_neg]
      simp only [show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      exact h.trans_eq (by ring))
  simpa only [d,t,C,Δ,M,show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hr

end RareEntropyCritical
