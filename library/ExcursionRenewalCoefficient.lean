module

public import ExcursionRenewalSize
public import ExcursionHeadlineConstants

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Classical
noncomputable section
namespace ExcursionRenewalLinear
open ExcursionOccupationBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : ℕ → Ω → ℝ} {κ : ℝ}

/-- Integrand of the tilted mean of `log A`. -/
def tiltLog (A : ℕ → Ω → ℝ) (κ : ℝ) (x : Ω) : ℝ := (A 0 x)^κ * Real.log (A 0 x)

theorem Root.meanCap_mono (h : Root μ A κ) : Monotone (meanCap μ A κ) := fun _ _ hbc =>
  integral_mono (h.meanCap_integrable _) (h.meanCap_integrable _) (fun x =>
    mul_le_mul_of_nonneg_left (min_le_min_left _ hbc) (Real.rpow_nonneg (h.nonneg 0 x) κ))

omit [IsProbabilityMeasure μ] in
theorem Root.tiltLog_measurable (h : Root μ A κ) : Measurable (tiltLog A κ) :=
  ((Real.continuous_rpow_const h.pos.le).measurable.comp (h.meas 0)).mul
    (Real.measurable_log.comp (h.meas 0))

theorem Root.meanCap_le (h : Root μ A κ) (hL : Integrable (tiltLog A κ) μ) (b : ℝ) :
    meanCap μ A κ b ≤ ∫ x, tiltLog A κ x ∂μ :=
  integral_mono (h.meanCap_integrable b) hL (fun x =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg (h.nonneg 0 x) κ))

theorem Root.meanCap_finite (h : Root μ A κ) (hL : Integrable (tiltLog A κ) μ) :
    Tendsto (meanCap μ A κ) atTop (𝓝 (∫ x, tiltLog A κ x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => |tiltLog A κ x|)
    (.of_forall fun b => (h.meanCap_integrable b).aestronglyMeasurable) ?_ hL.abs (ae_of_all _ fun x => ?_)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
    filter_upwards with x
    have hak := Real.rpow_nonneg (h.nonneg 0 x) κ
    unfold tiltLog
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rcases le_total (Real.log (A 0 x)) b with h1 | h1
    · rw [min_eq_left h1]
    · rw [min_eq_right h1, abs_of_nonneg hb]; exact h1.trans (le_abs_self _)
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (Real.log (A 0 x))] with b hb
    unfold tiltLog
    rw [min_eq_left hb]

theorem Root.meanCap_infinite (h : Root μ A κ) (hL : ¬ Integrable (tiltLog A κ) μ) :
    Tendsto (meanCap μ A κ) atTop atTop := by
  by_cases hbd : BddAbove (range (meanCap μ A κ))
  swap
  · exact tendsto_atTop_atTop_of_monotone' h.meanCap_mono hbd
  have hl := tendsto_atTop_ciSup h.meanCap_mono hbd
  let l := ⨆ b, meanCap μ A κ b
  change Tendsto _ _ (𝓝 l) at hl
  exfalso
  apply hL
  have hle (b : ℝ) : meanCap μ A κ b ≤ l := h.meanCap_mono.ge_of_tendsto hl b
  let f : ℕ → Ω → ℝ := fun n x => (A 0 x)^κ * min (Real.log (A 0 x)) n - (A 0 x)^κ * min (Real.log (A 0 x)) 0
  have hfi (n) : Integrable (f n) μ := (h.meanCap_integrable _).sub (h.meanCap_integrable _)
  have hf0 (n) (x) : 0 ≤ f n x := sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (min_le_min_left _ (Nat.cast_nonneg n)) (Real.rpow_nonneg (h.nonneg 0 x) κ))
  let F : Ω → ℝ := fun x => tiltLog A κ x - (A 0 x)^κ * min (Real.log (A 0 x)) 0
  have hFm : Measurable F := h.tiltLog_measurable.sub
    (((Real.continuous_rpow_const h.pos.le).measurable.comp (h.meas 0)).mul
      ((Real.measurable_log.comp (h.meas 0)).min measurable_const))
  have hF0 (x) : 0 ≤ F x := sub_nonneg.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _)
    (Real.rpow_nonneg (h.nonneg 0 x) κ))
  have hev (x) : ∀ᶠ n : ℕ in atTop, f n x = F x := by
    obtain ⟨N,hN⟩ := exists_nat_ge (Real.log (A 0 x))
    filter_upwards [eventually_ge_atTop N] with n hn
    have : Real.log (A 0 x) ≤ n := hN.trans (by exact_mod_cast hn)
    simp only [f, F, tiltLog, min_eq_left this]
  have hfin : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal (l - meanCap μ A κ 0) := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂μ := by
        refine lintegral_congr fun x => ?_
        have : Tendsto (fun n => ENNReal.ofReal (f n x)) atTop (𝓝 (ENNReal.ofReal (F x))) :=
          tendsto_const_nhds.congr' ((hev x).mono fun n hn => congrArg ENNReal.ofReal hn.symm)
        exact this.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop :=
        lintegral_liminf_le' fun n => (hfi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ _ := by
        have hb (n : ℕ) : (∫⁻ x, ENNReal.ofReal (f n x) ∂μ) ≤ ENNReal.ofReal (l - meanCap μ A κ 0) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hfi n) (ae_of_all _ (hf0 n))]
          apply ENNReal.ofReal_le_ofReal
          have : (∫ x, f n x ∂μ) = meanCap μ A κ n - meanCap μ A κ 0 :=
            integral_sub (h.meanCap_integrable _) (h.meanCap_integrable _)
          rw [this]
          linarith [hle n]
        exact (liminf_le_liminf (.of_forall hb)).trans_eq (liminf_const _)
  have hFi : Integrable F μ := ⟨hFm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hF0)).2 (hfin.trans_lt ENNReal.ofReal_lt_top)⟩
  have := hFi.add (h.meanCap_integrable 0)
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, F, sub_add_cancel]

theorem log_inv_atTop : Tendsto (fun t : ℝ => Real.log t⁻¹) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

theorem small_t : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t h₀ h₁
  exact ⟨h₀,h₁⟩

/-- Elementary renewal theorem for the tilted walk, for every law: arithmetic steps and an infinite
mean are allowed. -/
theorem Root.visits_size (h : Root μ A κ) (hk1 : 1 ≤ κ) :
    Tendsto (fun t => visits μ A κ t / Real.log t⁻¹) (𝓝[>] 0)
      (𝓝 (if Integrable (tiltLog A κ) μ then (∫ x, tiltLog A κ x ∂μ)⁻¹ else 0)) := by
  obtain ⟨C,hC,hU⟩ := h.visits_upper hk1
  obtain ⟨C',hC',hLo⟩ := h.visits_lower hk1
  have hpos : Integrable (tiltLog A κ) μ → 0 < ∫ x, tiltLog A κ x ∂μ :=
    (ExcursionHeadlineConstants.actual_tilted_mean μ A (h.meas 0) (h.nonneg 0) h.nontrivial h.pos
      h.int h.root).1
  -- a cap whose mean is large enough
  have hcap (a : ℝ) (ha : (if Integrable (tiltLog A κ) μ then (∫ x, tiltLog A κ x ∂μ)⁻¹ else 0) < a) :
      ∃ b : ℝ, 0 ≤ b ∧ 0 < meanCap μ A κ b ∧ 1 < a * meanCap μ A κ b := by
    by_cases hI : Integrable (tiltLog A κ) μ
    · rw [ite_eq_left hI] at ha
      have hm := hpos hI
      have ha0 : 0 < a := (inv_pos.mpr hm).trans ha
      have h1 : a⁻¹ < ∫ x, tiltLog A κ x ∂μ := (inv_lt_comm₀ ha0 hm).mpr ha
      obtain ⟨b,hb1,hb0⟩ := (((h.meanCap_finite hI).eventually (lt_mem_nhds h1)).and
        (eventually_ge_atTop (0:ℝ))).exists
      refine ⟨b,hb0,(inv_pos.mpr ha0).trans hb1,?_⟩
      calc
        1 = a * a⁻¹ := (mul_inv_cancel₀ ha0.ne').symm
        _ < _ := mul_lt_mul_of_pos_left hb1 ha0
    · rw [ite_eq_right hI] at ha
      obtain ⟨b,hb1,hb0⟩ := (((h.meanCap_infinite hI).eventually (eventually_gt_atTop a⁻¹)).and
        (eventually_ge_atTop (0:ℝ))).exists
      refine ⟨b,hb0,(inv_pos.mpr ha).trans hb1,?_⟩
      calc
        1 = a * a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
        _ < _ := mul_lt_mul_of_pos_left hb1 ha
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases hI : Integrable (tiltLog A κ) μ
    · rw [ite_eq_left hI] at ha
      let m := ∫ x, tiltLog A κ x ∂μ
      have hm : 0 < m := hpos hI
      have ham : a * m < 1 := by
        calc
          _ < m⁻¹ * m := mul_lt_mul_of_pos_right ha hm
          _ = 1 := inv_mul_cancel₀ hm.ne'
      have hcp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ meanCap μ A κ (2 * Real.log t⁻¹) := by
        have := (h.meanCap_finite hI).comp (log_inv_atTop.const_mul_atTop (zero_lt_two (α := ℝ)))
        filter_upwards [this.eventually (lt_mem_nhds hm)] with t ht using ht.le
      filter_upwards [small_t, hcp, log_inv_atTop.eventually (eventually_gt_atTop (C'/(1-a*m)))] with t ht hc hl
      have hL : 0 < Real.log t⁻¹ := Real.log_pos ((one_lt_inv₀ ht.1).mpr ht.2)
      have h1 := hLo t ht hc
      have h2 : meanCap μ A κ (2 * Real.log t⁻¹) * visits μ A κ t ≤ m * visits μ A κ t :=
        mul_le_mul_of_nonneg_right (h.meanCap_le hI _) (h.visits_nonneg t)
      rw [div_lt_iff₀ (by linarith)] at hl
      rw [lt_div_iff₀ hL]
      by_contra hn
      have hn' := mul_le_mul_of_nonneg_left (not_lt.mp hn) hm.le
      nlinarith
    · rw [ite_eq_right hI] at ha
      filter_upwards [small_t] with t ht
      have hL : 0 < Real.log t⁻¹ := Real.log_pos ((one_lt_inv₀ ht.1).mpr ht.2)
      exact ha.trans_le (div_nonneg (h.visits_nonneg t) hL.le)
  · intro a ha
    obtain ⟨b,hb0,hM,hb⟩ := hcap a ha
    let M := meanCap μ A κ b
    have hd : 0 < a*M - 1 := sub_pos.mpr hb
    filter_upwards [small_t, log_inv_atTop.eventually (eventually_gt_atTop ((b+C*(b+2))/(a*M-1)))] with t ht hl
    have hL : 0 < Real.log t⁻¹ := Real.log_pos ((one_lt_inv₀ ht.1).mpr ht.2)
    have h1 := hU t ⟨ht.1,ht.2.le⟩ b hb0 hM.le
    rw [div_lt_iff₀ hd] at hl
    rw [div_lt_iff₀ hL]
    by_contra hn
    have hn' := mul_le_mul_of_nonneg_left (not_lt.mp hn) hM.le
    change M * _ ≤ M * _ at hn'
    change M * _ ≤ _ at h1
    nlinarith

theorem iterlog_facts : Tendsto (fun L : ℝ => Real.log L) atTop atTop ∧
    Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) ∧
    Tendsto (fun L : ℝ => Real.log (Real.log L) / Real.log L) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
    have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa using this
  exact ⟨Real.tendsto_log_atTop, h1, h1.comp Real.tendsto_log_atTop⟩

/-- If the capped tilted mean grows like `c log b`, the renewal function is `L/(c log L)`. -/
theorem Root.visits_loglog (h : Root μ A κ) (hk1 : 1 ≤ κ) {c : ℝ} (hc : 0 < c)
    (hm : Tendsto (fun b => meanCap μ A κ b / Real.log b) atTop (𝓝 c)) :
    Tendsto (fun t => visits μ A κ t * Real.log (Real.log t⁻¹) / Real.log t⁻¹) (𝓝[>] 0) (𝓝 c⁻¹) := by
  obtain ⟨C,hC,hU⟩ := h.visits_upper hk1
  obtain ⟨C',hC',hLo⟩ := h.visits_lower hk1
  obtain ⟨f1,f2,f3⟩ := iterlog_facts
  -- upper cap b = L / log L
  let b : ℝ → ℝ := fun L => L / Real.log L
  have hb : Tendsto b atTop atTop := by
    have hz : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨f2, ?_⟩
      filter_upwards [eventually_gt_atTop (1:ℝ)] with L hL
      exact div_pos (Real.log_pos hL) (by linarith)
    refine (tendsto_inv_nhdsGT_zero.comp hz).congr fun L => ?_
    simp only [Function.comp_apply, inv_div, b]
  have hlogb : Tendsto (fun L => Real.log (b L) / Real.log L) atTop (𝓝 1) := by
    have : Tendsto (fun L : ℝ => 1 - Real.log (Real.log L) / Real.log L) atTop (𝓝 (1-0)) := f3.const_sub 1
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with L hL
    have hL0 : 0 < L := (Real.exp_pos _).trans hL
    have hl : 1 < Real.log L := by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos _) hL
    simp only [b]
    rw [Real.log_div hL0.ne' (by linarith), sub_div, div_self (by linarith)]
  have hMu : Tendsto (fun L => meanCap μ A κ (b L) / Real.log L) atTop (𝓝 c) := by
    have := (hm.comp hb).mul hlogb
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [hb.eventually (eventually_gt_atTop (1:ℝ))] with L hL
    have : Real.log (b L) ≠ 0 := (Real.log_pos hL).ne'
    simp only [Function.comp_apply]
    field_simp
  have hlog2 : Tendsto (fun L : ℝ => Real.log (2*L) / Real.log L) atTop (𝓝 1) := by
    have : Tendsto (fun L : ℝ => Real.log 2 / Real.log L + 1) atTop (𝓝 (0+1)) :=
      (f1.const_div_atTop _).add_const 1
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with L hL
    rw [Real.log_mul two_ne_zero (by linarith), add_div, div_self (Real.log_pos hL).ne']
  have hMl : Tendsto (fun L => meanCap μ A κ (2*L) / Real.log L) atTop (𝓝 c) := by
    have := (hm.comp (tendsto_id.const_mul_atTop (zero_lt_two (α := ℝ)))).mul hlog2
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with L hL
    have : Real.log (2*L) ≠ 0 := (Real.log_pos (by linarith)).ne'
    simp only [Function.comp_apply, id_eq]
    field_simp
  have hup : Tendsto (fun L : ℝ => (1 + (b L + C*(b L+2))/L) / (meanCap μ A κ (b L) / Real.log L)) atTop (𝓝 c⁻¹) := by
    have h1 : Tendsto (fun L : ℝ => (b L + C*(b L+2))/L) atTop (𝓝 0) := by
      have : Tendsto (fun L : ℝ => (1+C) * (Real.log L)⁻¹ + 2*C/L) atTop (𝓝 ((1+C)*0+0)) :=
        (f1.inv_tendsto_atTop.const_mul _).add (tendsto_id.const_div_atTop _)
      rw [mul_zero, zero_add] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop (1:ℝ)] with L hL
      have : Real.log L ≠ 0 := (Real.log_pos hL).ne'
      have : L ≠ 0 := by linarith
      simp only [b]
      field_simp
      ring
    have := (h1.const_add 1).div hMu hc.ne'
    rwa [add_zero, one_div] at this
  have hlw : Tendsto (fun L : ℝ => (1 - C'/L) / (meanCap μ A κ (2*L) / Real.log L)) atTop (𝓝 c⁻¹) := by
    have := ((tendsto_id.const_div_atTop C').const_sub 1).div hMl hc.ne'
    rwa [sub_zero, one_div] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlw.comp log_inv_atTop) (hup.comp log_inv_atTop) ?_ ?_
  · filter_upwards [small_t, log_inv_atTop.eventually (eventually_gt_atTop (1:ℝ)),
      log_inv_atTop.eventually (hMl.eventually (lt_mem_nhds hc))] with t ht hl hq
    let L := Real.log t⁻¹
    have hL : 0 < L := by change 1 < L at hl; linarith
    have hll : 0 < Real.log L := Real.log_pos hl
    have hM : 0 < meanCap μ A κ (2*L) := by
      have := mul_pos hq hll
      rwa [div_mul_cancel₀ _ hll.ne'] at this
    have h1 := hLo t ht hM.le
    change (1 - C'/L) / (meanCap μ A κ (2*L) / Real.log L) ≤ visits μ A κ t * Real.log L / L
    rw [div_div_eq_mul_div, div_le_div_iff₀ hM hL]
    have h2 : (1 - C'/L) * L = L - C' := by field_simp
    calc
      _ = ((1 - C'/L) * L) * Real.log L := by ring
      _ = (L - C') * Real.log L := by rw [h2]
      _ ≤ (meanCap μ A κ (2*L) * visits μ A κ t) * Real.log L :=
        mul_le_mul_of_nonneg_right (by change L ≤ _ at h1; linarith) hll.le
      _ = _ := by ring
  · filter_upwards [small_t, log_inv_atTop.eventually (eventually_gt_atTop (1:ℝ)),
      log_inv_atTop.eventually (hMu.eventually (lt_mem_nhds hc))] with t ht hl hq
    let L := Real.log t⁻¹
    have hL : 0 < L := by change 1 < L at hl; linarith
    have hll : 0 < Real.log L := Real.log_pos hl
    have hM : 0 < meanCap μ A κ (b L) := by
      have := mul_pos hq hll
      rwa [div_mul_cancel₀ _ hll.ne'] at this
    have h1 := hU t ⟨ht.1,ht.2.le⟩ (b L) (div_pos hL hll).le hM.le
    change visits μ A κ t * Real.log L / L ≤ (1 + (b L + C*(b L+2))/L) / (meanCap μ A κ (b L) / Real.log L)
    rw [div_div_eq_mul_div, div_le_div_iff₀ hL hM]
    have h2 : (1 + (b L + C*(b L+2))/L) * L = L + b L + C*(b L+2) := by field_simp; ring
    calc
      _ = (meanCap μ A κ (b L) * visits μ A κ t) * Real.log L := by ring
      _ ≤ (L + b L + C*(b L+2)) * Real.log L := mul_le_mul_of_nonneg_right h1 hll.le
      _ = ((1 + (b L + C*(b L+2))/L) * L) * Real.log L := by rw [h2]
      _ = _ := by ring

end ExcursionRenewalLinear

namespace ExcursionRenewalLaw
open ExcursionRenewalLinear ExcursionTaylorBridge ExcursionPhysicalCorrector

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Ω → ℝ}

/-- Transfer of a size law for the renewal function to the Lyapunov exponent. -/
theorem transfer_size {n : ℕ} (h : Root μ A ((n+1:ℕ):ℝ)) (σ : ℝ → ℝ) {l : ℝ}
    (hσ : Tendsto σ (𝓝[>] 0) atTop)
    (hV : Tendsto (fun t => visits μ A ((n+1:ℕ):ℝ) t / σ t) (𝓝[>] 0) (𝓝 l)) :
    Tendsto (fun t => (ExcursionPhysicalLambda.stationaryRate μ A t -
        ∑ j ∈ Finset.range n, jet (B μ (A 0) n) (j+1)*t^(j+1)) / (t^((n+1:ℕ):ℝ) * σ t)) (𝓝[>] 0)
      (𝓝 ((-1:ℝ)^n * ((delta μ A ((n+1:ℕ):ℝ))^2 / ((n+1:ℕ):ℝ)) * l)) := by
  obtain ⟨_,_,⟨C,hC⟩,_⟩ := integer_root_law h
  let k : ℝ := ((n+1:ℕ):ℝ)
  let c : ℝ := (-1:ℝ)^n * ((delta μ A k)^2 / k)
  let E := fun t => ExcursionPhysicalLambda.stationaryRate μ A t -
    ∑ j ∈ Finset.range n, jet (B μ (A 0) n) (j+1)*t^(j+1)
  have hz : Tendsto (fun t => |C| * (σ t)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa using hσ.inv_tendsto_atTop.const_mul |C|
  have herr : Tendsto (fun t => E t / (t^k * σ t) - c * (visits μ A k t / σ t)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ hz
    filter_upwards [hC, small_t, hσ.eventually (eventually_gt_atTop (0:ℝ))] with t h1 ht hs
    have htk : 0 < t^k := Real.rpow_pos_of_pos ht.1 _
    have he : E t / (t^k * σ t) - c * (visits μ A k t / σ t) =
        (E t - c * (t^k * visits μ A k t)) / (t^k * σ t) := by field_simp
    rw [he, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos htk hs), div_le_iff₀ (mul_pos htk hs)]
    have h2 : |C| * (σ t)⁻¹ * (t^k * σ t) = |C| * t^k := by field_simp
    rw [h2]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) htk.le)
  have := herr.add (hV.const_mul c)
  rw [zero_add] at this
  refine this.congr fun t => ?_
  change E t / (t^k * σ t) - c * (visits μ A k t / σ t) + c * (visits μ A k t / σ t) = E t / (t^k * σ t)
  ring

/-- The leading coefficient at every integer root, for every law. Unlike `actual_integer_lyapunov`,
no nonarithmetic hypothesis is used. -/
theorem integer_root_coefficient {n : ℕ} (h : Root μ A ((n+1:ℕ):ℝ)) :
    let k : ℝ := ((n+1:ℕ):ℝ)
    Tendsto (fun t => (ExcursionPhysicalLambda.stationaryRate μ A t -
        ∑ j ∈ Finset.range n, jet (B μ (A 0) n) (j+1)*t^(j+1)) / (t^k * Real.log t⁻¹)) (𝓝[>] 0)
      (𝓝 (if Integrable (tiltLog A k) μ then
        (-1:ℝ)^n * (delta μ A k)^2 / (k * ∫ x, tiltLog A k x ∂μ) else 0)) := by
  intro k
  have hk1 : 1 ≤ k := by dsimp [k]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have := transfer_size h (fun t => Real.log t⁻¹) log_inv_atTop (h.visits_size hk1)
  convert this using 2
  change _ = (-1:ℝ)^n * ((delta μ A k)^2 / k) * (if Integrable (tiltLog A k) μ then (∫ x, tiltLog A k x ∂μ)⁻¹ else 0)
  split_ifs
  · rw [div_eq_mul_inv, mul_inv]; ring
  · rw [mul_zero]

/-- Exact size when the capped tilted mean grows logarithmically. -/
theorem integer_root_loglog {n : ℕ} (h : Root μ A ((n+1:ℕ):ℝ)) {c : ℝ} (hc : 0 < c)
    (hm : Tendsto (fun b => meanCap μ A ((n+1:ℕ):ℝ) b / Real.log b) atTop (𝓝 c)) :
    let k : ℝ := ((n+1:ℕ):ℝ)
    Tendsto (fun t => (ExcursionPhysicalLambda.stationaryRate μ A t -
        ∑ j ∈ Finset.range n, jet (B μ (A 0) n) (j+1)*t^(j+1)) /
          (t^k * (Real.log t⁻¹ / Real.log (Real.log t⁻¹)))) (𝓝[>] 0)
      (𝓝 ((-1:ℝ)^n * ((delta μ A k)^2 / k) * c⁻¹)) := by
  intro k
  have hk1 : 1 ≤ k := by dsimp [k]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨_,f2,_⟩ := iterlog_facts
  have hσ : Tendsto (fun t : ℝ => Real.log t⁻¹ / Real.log (Real.log t⁻¹)) (𝓝[>] 0) atTop := by
    have hz : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨f2, ?_⟩
      filter_upwards [eventually_gt_atTop (1:ℝ)] with L hL
      exact div_pos (Real.log_pos hL) (by linarith)
    refine ((tendsto_inv_nhdsGT_zero.comp hz).comp log_inv_atTop).congr fun t => ?_
    simp only [Function.comp_apply, inv_div]
  refine transfer_size h _ hσ ((h.visits_loglog hk1 hc hm).congr fun t => ?_)
  rw [div_div_eq_mul_div]

end ExcursionRenewalLaw
