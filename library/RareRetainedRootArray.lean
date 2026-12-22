module

public import RareStationaryHeavyArray
public import RareInteriorSchedule

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators
noncomputable section

namespace RareStationaryCharacteristicProduct
open RareRawStationaryBlock RareBlockCharacteristic ExcursionPerpetuityAtRoot
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

/-- Product limit for the actual retained B−D score, with the number of
independent words still floor(n/B), not floor(n/(B−D)). -/
theorem retained_product_of_test
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w) (hi : iIndepFun A μ)
    {q : ℝ} (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (u h : J → ℝ) (n : ℝ → ℕ) (s : ℝ → ℝ) (C : ℂ) {τ : ℝ}
    (hs : ∀ᶠ a in 𝓝[>] (0:ℝ), 0<s a)
    (hBs : Tendsto (fun a => (RareBlockBudgets.block a:ℝ)*s a) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hT : Tendsto (fun a => (n a:ℝ)*s a) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (hV : Tendsto (fun a : ℝ => ((s a)⁻¹ •
      (∫ w, test u h (a*block ((1-q)/q) 0 (RareInteriorSchedule.interior q a) (fun j => A j w)) ∂μ))/
        (RareInteriorSchedule.interior q a:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 C)) :
    Tendsto (fun a : ℝ => (∫ w, osc u h
      (a*block ((1-q)/q) 0 (RareInteriorSchedule.interior q a) (fun j => A j w)) ∂μ)^
      (n a/RareBlockBudgets.block a))
      (𝓝[>] (0:ℝ)) (𝓝 (Complex.exp (τ • C))) := by
  let c := (1-q)/q
  let m := RareInteriorSchedule.interior q
  let U (a : ℝ) := ∫ w, test u h (a*block c 0 (m a) (fun j => A j w)) ∂μ
  let V (a : ℝ) := ((s a)⁻¹ • U a)/(m a:ℂ)
  let D (a : ℝ) := (m a:ℝ)*s a
  let N (a : ℝ) := n a/RareBlockBudgets.block a
  have hm := (RareInteriorSchedule.retained_diverges hq0 hq1).eventually (eventually_gt_atTop 0)
  have hD : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hBs
    · exact hs.mono (fun _ ha => mul_nonneg (Nat.cast_nonneg _) ha.le)
    · refine hs.mono (fun a ha => mul_le_mul_of_nonneg_right ?_ ha.le)
      exact Nat.cast_le.mpr (Nat.sub_le ..)
  have hN : Tendsto (fun a => (N a:ℝ)*D a) (𝓝[>] (0:ℝ)) (𝓝 τ) := by
    simpa only [N,D,mul_assoc] using RareInteriorSchedule.retained_exposure hq0 hq1 n s hBs hT
      (hs.mono fun _ h => h.le)
  have hu : ∀ᶠ a : ℝ in 𝓝[>] 0, D a • V a = U a := by
    filter_upwards [hm,hs] with a hb ha
    have hc : (m a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have heq : ((s a : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    simp only [D,V,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_inv]
    field_simp [hc,heq]
  have hchar : ∀ᶠ a : ℝ in 𝓝[>] 0, ‖1+D a • V a‖≤1 := by
    filter_upwards [hu] with a ha
    rw [ha,← osc_block_eq_one_add_test μ A hA hn hi hq0 hq1 hqM u h a (m a)]
    have hnorm := norm_integral_le_of_norm_le
      (μ := μ) (g := fun _ : Ω => (1:ℝ)) (f := fun w =>
        osc u h (a*block c 0 (m a) (fun j => A j w)))
      (integrable_const 1) (ae_of_all _ fun _ => (osc_norm_one u h _).le)
    simpa using hnorm
  refine (characteristic_of_scaled_blocks N D V C τ hD hN hV hchar).congr' ?_
  filter_upwards [hu] with a ha
  rw [ha,← osc_block_eq_one_add_test μ A hA hn hi hq0 hq1 hqM u h a (m a)]

theorem heavy_block_scale_zero {k : ℝ} (hk : 1≤k) :
    Tendsto (fun a : ℝ => (RareBlockBudgets.block a:ℝ)*a^k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0<a := self_mem_nhdsWithin
  refine squeeze_zero' ?_ ?_ RareBlockBudgets.terminal
  · filter_upwards [hpos] with a ha
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg ha.le _)
  · filter_upwards [hpos,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with a ha hlt
    rw [show a*(RareBlockBudgets.block a:ℝ)=(RareBlockBudgets.block a:ℝ)*a by ring]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ha hlt.le hk)
      (Nat.cast_nonneg _)

theorem critical_scale_positive : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 0<RareCriticalInnovation.ρ a := by
  have hlog : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 1≤RareBlockBudgets.ℓ a :=
    RareBlockBudgets.log_tends.eventually (eventually_ge_atTop 1)
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),hlog] with a ha hL
  change 0<a^2*RareBlockBudgets.ℓ a
  exact mul_pos (sq_pos_of_pos ha) (zero_lt_one.trans_le hL)

theorem critical_block_scale_zero :
    Tendsto (fun a : ℝ => (RareBlockBudgets.block a:ℝ)*RareCriticalInnovation.ρ a)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hlog : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 1≤RareBlockBudgets.ℓ a :=
    RareBlockBudgets.log_tends.eventually (eventually_ge_atTop 1)
  have hr (a : ℝ) : RareCriticalInnovation.ρ a = a^2*RareBlockBudgets.ℓ a := rfl
  have hdlim : Tendsto (fun a : ℝ => 2*(a^2*(RareBlockBudgets.ℓ a)^6))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_two, Real.rpow_natCast, mul_zero] using
      (RareBlockBudgets.power_log (r := 2) (by norm_num) (6:ℕ)).const_mul 2
  refine squeeze_zero' (critical_scale_positive.mono fun a ha => mul_nonneg (Nat.cast_nonneg _) ha.le) ?_ hdlim
  filter_upwards [hlog] with a hL
  rw [hr]
  calc
    _ ≤ (2*(RareBlockBudgets.ℓ a)^5)*(a^2*RareBlockBudgets.ℓ a) :=
      mul_le_mul_of_nonneg_right (RareBlockBudgets.block_bounds hL).2 (by positivity)
    _ = _ := by ring

-- Bounded elaboration for the original-word heavy retained array.
set_option maxHeartbeats 600000 in
theorem interior_stationary_heavy_product
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hi : iIndepFun A μ) (hne : ¬ A 0 =ᵐ[μ] fun _ => (1:ℝ))
    {k q H : ℝ} (hk1 : 1<k) (hk2 : k<2) (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (hIA : ∀ n, Integrable (A n) μ)
    (hkI : Integrable (fun w => (A 0 w)^k) μ) (hroot : (∫ w, (A 0 w)^k ∂μ)=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂μ,
      0 < A 0 w → Real.log (A 0 w) ∈ AddSubgroup.zmultiples b))
    (hm : Integrable (fun w => (A 0 w)^k*Real.log (A 0 w)) μ)
    (u h : J → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H)
    (n : ℝ → ℕ) {τ : ℝ}
    (hT : Tendsto (fun a => (n a:ℝ)*a^k) (𝓝[>] (0:ℝ)) (𝓝 τ)) :
    let c := (1-q)/q
    let X := fun w => perpetuity A w-1
    let Δ := ∫ w, ExcursionIncrement.inc k (X w) ∂μ
    let M := ∫ w, (A 0 w)^k*Real.log (A 0 w) ∂μ
    Tendsto (fun a : ℝ => (∫ w, osc u h (a*block c 0 (RareInteriorSchedule.interior q a) (fun j => A j w)) ∂μ)^(n a/RareBlockBudgets.block a))
      (𝓝[>] (0:ℝ))
      (𝓝 (Complex.exp (τ • (((c^k*Δ^2)/M) • (∫ x in Ioi (0:ℝ), x^(-1-k) • test u h x))))) := by
  dsimp only
  have hs : ∀ᶠ a : ℝ in 𝓝[>] 0, 0<a^k :=
    (show ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 0<a from self_mem_nhdsWithin).mono
      fun a ha => Real.rpow_pos_of_pos ha _
  refine retained_product_of_test μ A hA hn hi hq0 hq1 hqM u h n (fun a => a^k) _ hs
    (heavy_block_scale_zero hk1.le) hT ?_
  refine (RareStationaryResized.actual_stationary_heavy_at μ A hA hn hd hi hne hk1 hk2 hq0 hq1 hqM
    hIA hkI hroot hna hm u h hH hh _ (RareInteriorSchedule.retained_diverges hq0 hq1)
    (Eventually.of_forall fun a => Nat.sub_le ..)).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with a ha
  rw [Real.rpow_neg ha.le]

-- Bounded elaboration for the original-word critical retained array.
set_option maxHeartbeats 600000 in
theorem interior_stationary_critical_product
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hi : iIndepFun A μ) (hne : ¬ A 0 =ᵐ[μ] fun _ => (1:ℝ))
    {q H : ℝ} (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (hIA : ∀ n, Integrable (A n) μ)
    (hkI : Integrable (fun w => (A 0 w)^(2:ℝ)) μ) (hroot : (∫ w, (A 0 w)^(2:ℝ) ∂μ)=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂μ,
      0 < A 0 w → Real.log (A 0 w) ∈ AddSubgroup.zmultiples b))
    (hm : Integrable (fun w => (A 0 w)^(2:ℝ)*Real.log (A 0 w)) μ)
    (u h : J → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H)
    (n : ℝ → ℕ) {τ : ℝ}
    (hT : Tendsto (fun a => (n a:ℝ)*RareCriticalInnovation.ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ)) :
    let c := (1-q)/q
    let X := fun w => perpetuity A w-1
    let Δ := ∫ w, ExcursionIncrement.inc 2 (X w) ∂μ
    let M := ∫ w, (A 0 w)^(2:ℝ)*Real.log (A 0 w) ∂μ
    Tendsto (fun a : ℝ => (∫ w, osc u h (a*block c 0 (RareInteriorSchedule.interior q a) (fun j => A j w)) ∂μ)^(n a/RareBlockBudgets.block a))
      (𝓝[>] (0:ℝ))
      (𝓝 (Complex.exp (τ • (((c^(2:ℝ)*Δ^2)/(2*M)) • test₂ u h 0)))) := by
  dsimp only
  exact retained_product_of_test μ A hA hn hi hq0 hq1 hqM u h n RareCriticalInnovation.ρ _
    critical_scale_positive critical_block_scale_zero hT
    (RareStationaryResized.actual_stationary_critical_at μ A hA hn hd hi hne hq0 hq1 hqM
      hIA hkI hroot hna hm u h hH hh _ (RareInteriorSchedule.retained_diverges hq0 hq1)
      (Eventually.of_forall fun a => Nat.sub_le ..))
end RareStationaryCharacteristicProduct
