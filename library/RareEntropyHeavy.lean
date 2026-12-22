module

public import ExcursionNonintegerLyapunov
public import RareEntropyCritical
public import ExcursionVanishingPolynomial

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace RareEntropyHeavy
open ExcursionTaylorBridge ExcursionPerpetuityAtRoot

theorem linear_jet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → ℝ) (hAi : Integrable A μ) {q : ℝ} (hmean : (∫ w, A w ∂μ) = q)
    (hq : 0 ≤ q) (hq1 : q < 1) :
    jet (ExcursionPhysicalCorrector.B μ A 1) 1 = q/(1-q) := by
  let B := ExcursionPhysicalCorrector.B μ A 1
  let b := q/(1-q)
  have hI (j : Fin 1) : Integrable (fun ω => (A ω)^(j.val+1)) μ := by
    have hj : j = 0 := Subsingleton.elim _ _
    simpa [hj] using hAi
  have hm (j : Fin 1) : moments μ A j.val ≠ 1 := by
    have hj : j = 0 := Subsingleton.elim _ _
    simpa [hj,moments,hmean] using hq1.ne
  obtain ⟨C,_,hC⟩ := ExcursionAnalyticB.actual_B_regular_remainder μ A 1 hI hm
  have hc := hC.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self : 𝓝[>] (0:ℝ) ≤ 𝓝[≥] 0)
  have hb := RareEntropyCritical.linear_B_bound μ A hAi hmean hq hq1
  let v := jet B 1 - b
  let f (j : ℕ) : ℝ := if j = 0 then 0 else v
  have hbound : ∀ᶠ y : ℝ in 𝓝[>] 0, |∑ j ∈ Finset.range (1+1), f j*y^j| ≤
      (C+q^2/(1-q)^2)*y^(1+1:ℝ) := by
    filter_upwards [hc,hb] with y hy hz
    have he : ExcursionAnalyticB.P B 1 y = jet B 1*y := by
      unfold B
      rw [ExcursionAnalyticB.physical_P_positive_degrees μ A 1 hI y]
      simp
    have hs : (∑ j ∈ Finset.range (1+1), f j*y^j) =
        -((ExcursionPhysicalCorrector.B μ A 1 y) - ExcursionAnalyticB.P B 1 y) + (B y-b*y) := by
      rw [he,Finset.sum_range_succ,Finset.sum_range_one]
      simp [f,B,v,b]
      ring
    rw [hs]
    have e : -(B y - ExcursionAnalyticB.P B 1 y) + (B y - b*y) =
      (B y - b*y) - (B y - ExcursionAnalyticB.P B 1 y) := by ring
    change |-(B y - ExcursionAnalyticB.P B 1 y) + (B y - b*y)| ≤ _
    rw [e,show (1+1:ℝ)=((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact (abs_sub _ _).trans ((add_le_add hz hy).trans_eq (by ring))
  have hv := ExcursionVanishingPolynomial.vanish 1 f (k := (1+1:ℝ)) (by norm_num) _ hbound 1 le_rfl
  have hv' : v = 0 := by simpa [f] using hv
  exact sub_eq_zero.mp hv'

theorem heavy_scale_ratio {c : ℝ} (hc : 0 < c) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun a : ℝ => (c*a/(1-a))^k / a^k) (𝓝[>] (0:ℝ)) (𝓝 (c^k)) := by
  let u := fun a : ℝ => c/(1-a)
  have hu : Tendsto u (𝓝[>] 0) (𝓝 c) := by
    have h : ContinuousAt u 0 := continuousAt_const.div
        (continuousAt_const.sub continuousAt_id) (show (1:ℝ)-0 ≠ 0 by norm_num)
    simpa [u] using h.tendsto.mono_left nhdsWithin_le_nhds
  refine ((Real.continuous_rpow_const hk.le).continuousAt.tendsto.comp hu).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s:=Ioi 0),
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with a ha ha1
  have hap : 0 < a := ha
  have hu' : 0 < u a := div_pos hc (sub_pos.mpr ha1)
  change (u a)^k = (c*a/(1-a))^k / a^k
  rw [show c*a/(1-a) = u a*a by unfold u; ring,Real.mul_rpow hu'.le hap.le,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hap k).ne']

theorem transfer_power_limit_abs (f g : ℝ → ℝ) {k L K : ℝ} (hk : k < 2)
    (hf : Tendsto (fun a => f a/a^k) (𝓝[>] (0:ℝ)) (𝓝 L))
    (hb : ∀ᶠ a in 𝓝[>] (0:ℝ), |f a-g a| ≤ K*a^2) :
    Tendsto (fun a => g a/a^k) (𝓝[>] (0:ℝ)) (𝓝 L) := by
  have hPow : Tendsto (fun a : ℝ => K * a ^ (2-k)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0:ℝ) (2-k)
      (Or.inr (sub_nonneg.mpr hk.le))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    simpa [Real.zero_rpow (sub_pos.mpr hk).ne'] using h.const_mul K
  have hErr : Tendsto (fun a => (f a-g a)/a^k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hPow
    filter_upwards [hb,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a ha hap
    have hap' : 0 < a := hap
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (Real.rpow_pos_of_pos hap' _),
      Real.rpow_sub hap', ← mul_div_assoc,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact div_le_div_of_nonneg_right ha (Real.rpow_nonneg hap'.le k)
  have h := hf.sub hErr
  rw [sub_zero] at h
  apply h.congr
  intro x
  rw [← sub_div]
  congr 1
  ring

theorem actual_heavy_reverse_rate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hAm : ∀ i, Measurable (A i)) (hAn : ∀ i w, 0 ≤ A i w)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1:ℝ)))
    (hAi : Integrable (A 0) μ) {q : ℝ} (hmean : (∫ w, A 0 w ∂μ) = q)
    (hq : 0 < q) (hq1 : q < 1) {k : ℝ} (hk1 : 1 < k) (hk2 : k < 2)
    (hki : Integrable (fun w => (A 0 w)^k) μ)
    (hroot : (∫ w, (A 0 w)^k ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ w ∂μ, 0 < A 0 w → Real.log (A 0 w) ∈ AddSubgroup.zmultiples c))
    (hL : Integrable (fun w => (A 0 w)^k * Real.log (A 0 w)) μ) :
    let Δ := ∫ w, ExcursionIncrement.inc k (perpetuity A w-1) ∂μ
    let M := ∫ w, (A 0 w)^k * Real.log (A 0 w) ∂μ
    let C := (1-q)/q
    let t := fun a : ℝ => RareRawHMM.parameter a q
    let d := fun a => -Real.log (1-a) -
      ExcursionPhysicalLambda.stationaryRate μ (fun i w => (1-a)⁻¹ * A i w) (t a)
    Tendsto (fun a => d a/a^k) (𝓝[>] (0:ℝ)) (𝓝 (-(Real.pi/Real.sin (Real.pi*k))*C^k*Δ^2/(k*M))) := by
  dsimp only
  let Δ := ∫ w, ExcursionIncrement.inc k (perpetuity A w-1) ∂μ
  let M := ∫ w, (A 0 w)^k * Real.log (A 0 w) ∂μ
  let C := (1-q)/q
  let t := fun a : ℝ => C*a/(1-a)
  let L := ExcursionPhysicalLambda.stationaryRate μ A
  let d := fun a => -Real.log (1-a) -
    ExcursionPhysicalLambda.stationaryRate μ (fun i w => (1-a)⁻¹ * A i w) (RareRawHMM.parameter a q)
  have hk : 0 < k := zero_lt_one.trans hk1
  have hC : 0 < C := div_pos (sub_pos.mpr hq1) hq
  have ht (a : ℝ) : RareRawHMM.parameter a q = t a := by
    dsimp [RareRawHMM.parameter,t,C]
    rw [div_mul_eq_mul_div, div_div]
  let D := (Real.pi/Real.sin (Real.pi*k))*Δ^2/(k*M)
  have hsing := (ExcursionNonintegerLyapunov.actual_noninteger_lyapunov μ A hAm hAn hi hd hnot
    1 (by simpa using hk1) (by norm_num; exact hk2) hki hroot hna).2
  have hl : Tendsto (fun s => (L s-q/(1-q)*s)/s^k) (𝓝[>] 0) (𝓝 D) := by
    simp only [hL, ite_true,Finset.sum_range_one,Nat.zero_add,pow_one,
      linear_jet μ (A 0) hAi hmean hq.le hq1] at hsing
    exact hsing
  have hT := RareEntropyCritical.physical_t_right hC
  have htend := ((hl.comp hT).mul (heavy_scale_ratio hC hk)).neg
  have hF : Tendsto (fun a => -(L (t a)-q/(1-q)*t a)/a^k) (𝓝[>] 0) (𝓝 (-(D*C^k))) := by
    apply htend.congr'
    filter_upwards [hT.eventually (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))] with a ha
    have ha' : 0 < t a := ha
    change -((L (t a)-q/(1-q)*t a)/(t a)^k*((t a)^k/a^k)) = _
    rw [div_mul_div_comm,mul_comm ((t a)^k) (a^k),mul_div_mul_right _ _ (Real.rpow_pos_of_pos ha' k).ne', neg_div]
  have he := transfer_power_limit_abs (fun a => -(L (t a)-q/(1-q)*t a)) d hk2 hF
    (K := 6/(1-q)) (by
      filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
        (eventually_lt_nhds (show (0:ℝ)<min q ((1-q)/2) by positivity)).filter_mono nhdsWithin_le_nhds]
        with a ha hsmall
      have hAq : a ≤ q := hsmall.le.trans (min_le_left _ _)
      have hs : 2*a ≤ 1-q := by linarith [hsmall.le.trans (min_le_right q ((1-q)/2))]
      have h := RareEntropyDrift.physical_scaled_error μ A hAm hAn hi hd hAi hmean
        (show 0 < a from ha).le hq hq1 hAq hs
      change |d a + L (RareRawHMM.parameter a q) - q/(1-q)*RareRawHMM.parameter a q| ≤ _ at h
      rw [ht] at h
      rw [show -(L (t a)-q/(1-q)*t a)-d a = -(d a+L (t a)-q/(1-q)*t a) by ring,abs_neg]
      exact h.trans_eq (by ring))
  change Tendsto (fun a => d a/a^k) (𝓝[>] 0) (𝓝 (-(Real.pi/Real.sin (Real.pi*k))*C^k*Δ^2/(k*M)))
  convert he using 2
  unfold D
  ring

end RareEntropyHeavy
end
