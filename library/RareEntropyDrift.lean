module

public import RareRawHMM
public import RareExcursionLogCoupling
public import ExcursionPhysicalLambda

@[expose] public section

open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal Topology
namespace RareEntropyDrift
open ExcursionNonlinearStationary ExcursionStationaryApproximation

theorem pull_order {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (A B : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ A i) (hab : ∀ i, A i ≤ B i) (n : ℕ) :
    pull t n A ≤ pull t n B := by
  induction n generalizing A B with
  | zero => exact le_rfl
  | succ n ih =>
    have hi := ih (fun i => A (i+1)) (fun i => B (i+1))
      (fun i => ha (i+1)) (fun i => hab (i+1))
    have hn := pull_nonneg ht.1 n (fun i => A (i+1)) (fun i => ha (i+1))
    change step t (A 0) (pull t n (fun i => A (i+1))) ≤
      step t (B 0) (pull t n (fun i => B (i+1)))
    calc
      _ ≤ step t (B 0) (pull t n (fun i => A (i+1))) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hab 0) (add_nonneg ht.1 hn))
          (by linarith)
      _ ≤ _ := step_mono_nonneg ht.2 ((ha 0).trans (hab 0)) hn hi

theorem limit_order {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (A B : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ A i) (hab : ∀ i, A i ≤ B i) :
    limit t A ≤ limit t B :=
  le_of_tendsto_of_tendsto' (pull_tendsto ht A ha)
    (pull_tendsto ht B (fun i => (ha i).trans (hab i))) (pull_order ht A B ha hab)

theorem stationary_first_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ) (hAm : ∀ i, Measurable (A i))
    (hAn : ∀ i w, 0 ≤ A i w) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hAi : Integrable (A 0) μ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let W : Ω → ℝ := fun w => limit t (fun j => A (j+1) w)
    Integrable W μ ∧
      (∫ w, W w ∂μ) = (∫ w, A 0 w ∂μ) * ∫ w, ((t+W w)/(1+W w)) ∂μ := by
  dsimp only
  let W : Ω → ℝ := fun w => limit t (fun j => A (j+1) w)
  have hWm : Measurable W := limit_measurable ht _ (fun j => hAm (j+1)) (fun j w => hAn _ w)
  have hWn (w) : 0 ≤ W w := limit_nonneg ht _ (fun j => hAn _ w)
  have hA1i : Integrable (A 1) μ := by
    apply (integrable_map_measure measurable_id.aestronglyMeasurable (hAm 1).aemeasurable).1
    rw [hd 1]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable (hAm 0).aemeasurable).2 hAi
  have hWb (w) : W w ≤ A 1 w :=
    le_of_tendsto' (pull_tendsto ht _ (fun j => hAn (j+1) w))
      (fun n => pull_le_head ht n _ (fun j => hAn (j+1) w))
  have hWi : Integrable W μ := hA1i.mono hWm.aestronglyMeasurable (.of_forall (fun w => by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hWn w),abs_of_nonneg (hAn 1 w)] using hWb w))
  refine ⟨hWi,?_⟩
  have hf : Measurable (fun w => (t+W w)/(1+W w)) :=
    (measurable_const.add hWm).div (measurable_const.add hWm)
  have hstat := fresh_corrector_integral μ ht A hAm hAn hi hd id measurable_id hWi
  change (∫ y : ℝ, (∫ a : ℝ, step t a y ∂Measure.map (A 0) μ) ∂Measure.map W μ) =
    ∫ w, W w ∂μ at hstat
  change (∫ w, W w ∂μ) = _
  rw [← hstat]
  let g : ℝ → ℝ := fun y => (t+y)/(1+y)
  have hg : Measurable g := (measurable_const.add measurable_id).div (measurable_const.add measurable_id)
  have he (y : ℝ) : (∫ a, step t a y ∂Measure.map (A 0) μ) =
      g y * ∫ a, a ∂Measure.map (A 0) μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro a
    unfold step g
    ring
  simp_rw [he]
  rw [integral_mul_const, integral_map hWm.aemeasurable hg.aestronglyMeasurable,
    integral_map (f := fun y : ℝ => y) (hAm 0).aemeasurable measurable_id.aestronglyMeasurable]
  rw [mul_comm]

theorem shifted_rate_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B : ℕ → Ω → ℝ)
    (hAm : ∀ i, Measurable (A i)) (hBm : ∀ i, Measurable (B i))
    (hAn : ∀ i w, 0 ≤ A i w) (hAB : ∀ i w, A i w ≤ B i w)
    (hiA : iIndepFun A μ) (hiB : iIndepFun B μ)
    (hdA : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hdB : ∀ i, Measure.map (B i) μ = Measure.map (B 0) μ)
    (hAi : Integrable (A 0) μ) (hBi : Integrable (B 0) μ)
    (hq : (∫ w, A 0 w ∂μ) < 1) (hr : (∫ w, B 0 w ∂μ) < 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let q := ∫ w, A 0 w ∂μ
    let r := ∫ w, B 0 w ∂μ
    let L := ExcursionPhysicalLambda.stationaryRate μ B t -
      ExcursionPhysicalLambda.stationaryRate μ A t
    0 ≤ L ∧ L ≤ (r-q)*t / ((1-r)*(1-q)) := by
  dsimp only
  let q := ∫ w, A 0 w ∂μ
  let r := ∫ w, B 0 w ∂μ
  let U : Ω → ℝ := fun w => limit t (fun j => A (j+1) w)
  let V : Ω → ℝ := fun w => limit t (fun j => B (j+1) w)
  let g : ℝ → ℝ := fun x => (t+x)/(1+x)
  have hBn (i w) : 0 ≤ B i w := (hAn i w).trans (hAB i w)
  have hUn (w) : 0 ≤ U w := limit_nonneg ht _ (fun j => hAn (j+1) w)
  have hVn (w) : 0 ≤ V w := limit_nonneg ht _ (fun j => hBn (j+1) w)
  have hUV (w) : U w ≤ V w := limit_order ht _ _ (fun j => hAn (j+1) w) (fun j => hAB _ w)
  have hUm : Measurable U := limit_measurable ht _ (fun j => hAm (j+1)) (fun j w => hAn _ w)
  have hVm : Measurable V := limit_measurable ht _ (fun j => hBm (j+1)) (fun j w => hBn _ w)
  have hq₀ : 0 ≤ q := integral_nonneg (hAn 0)
  have hr₀ : 0 ≤ r := integral_nonneg (hBn 0)
  have hqr : q ≤ r := integral_mono hAi hBi (hAB 0)
  obtain ⟨hUi,hUeq⟩ := stationary_first_moment μ A hAm hAn hiA hdA hAi ht
  obtain ⟨hVi,hVeq⟩ := stationary_first_moment μ B hBm hBn hiB hdB hBi ht
  change Integrable U μ at hUi
  change Integrable V μ at hVi
  change (∫ w, U w ∂μ) = q*(∫ w, g (U w) ∂μ) at hUeq
  change (∫ w, V w ∂μ) = r*(∫ w, g (V w) ∂μ) at hVeq
  have hgi (W : Ω → ℝ) (hm : Measurable W) (hn : ∀ w, 0 ≤ W w) :
      Integrable (fun w => g (W w)) μ := by
    have hg : Measurable (fun w => g (W w)) :=
      (measurable_const.add hm).div (measurable_const.add hm)
    apply (integrable_const (1:ℝ)).mono hg.aestronglyMeasurable
    apply ae_of_all
    intro w
    have hv : 0 ≤ g (W w) := div_nonneg (add_nonneg ht.1 (hn w)) (by linarith [hn w])
    simp only [Real.norm_eq_abs,abs_of_nonneg hv,abs_one]
    exact (div_le_one (by linarith [hn w])).2 (by linarith [ht.2])
  have hUg := hgi U hUm hUn
  have hVg := hgi V hVm hVn
  have hg_le (w : Ω) : g (U w) ≤ t+U w :=
    div_le_self (add_nonneg ht.1 (hUn w)) (by linarith [hUn w])
  change q < 1 at hq
  change r < 1 at hr
  have hconst : (∫ _ : Ω, t ∂μ) = t := by simp
  have huBound : (∫ w, U w ∂μ) ≤ t*q/(1-q) := by
    have hb := integral_mono hUg ((integrable_const t).add hUi) hg_le
    simp only [Pi.add_apply,integral_add (integrable_const t) hUi,hconst] at hb
    have hh := mul_le_mul_of_nonneg_left hb hq₀
    rw [← hUeq] at hh
    apply (le_div_iff₀ (sub_pos.mpr hq)).2
    linarith
  have gapPoint (w : Ω) : g (V w)-g (U w) ≤ V w-U w := by
    have hp := ExcursionCoupling.step_lipschitz (a := (1:ℝ)) zero_le_one ht.1 ht.2 (hVn w) (hUn w)
    simp only [ExcursionCoupling.F,one_mul] at hp
    exact (le_abs_self _).trans (hp.trans_eq (abs_of_nonneg (sub_nonneg.mpr (hUV w))))
  have gapAvg : (∫ w, g (V w) ∂μ) - (∫ w, g (U w) ∂μ) ≤
      (∫ w, V w ∂μ) - (∫ w, U w ∂μ) := by
    have hh := integral_mono (hVg.sub hUg) (hVi.sub hUi) gapPoint
    simpa only [Pi.sub_apply, integral_sub hVg hUg, integral_sub hVi hUi] using hh
  have hbase : (∫ w, g (U w) ∂μ) ≤ t/(1-q) := by
    have h0 := integral_mono hUg ((integrable_const t).add hUi) hg_le
    simp only [Pi.add_apply,integral_add (integrable_const t) hUi,hconst] at h0
    calc
      _ ≤ t + t*q/(1-q) := h0.trans (add_le_add_right huBound t)
      _ = _ := by field_simp [(sub_pos.mpr hq).ne']; ring
  have hz : (∫ w, V w ∂μ) - (∫ w, U w ∂μ) ≤ (r-q)*t/((1-r)*(1-q)) := by
    have h₁ := mul_le_mul_of_nonneg_left gapAvg hr₀
    have h₂ := mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hqr)
    have hh : (1-r)*((∫ w, V w ∂μ) - (∫ w, U w ∂μ)) ≤ (r-q)*(t/(1-q)) := by
      rw [hVeq,hUeq] at h₁ ⊢
      linarith only [h₁,h₂]
    apply (le_div_iff₀ (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hq))).2
    have hy := mul_le_mul_of_nonneg_right hh (sub_pos.mpr hq).le
    rw [show (r-q)*(t/(1-q))*(1-q) = (r-q)*t by field_simp [(sub_pos.mpr hq).ne']] at hy
    linarith
  let L (W : Ω → ℝ) := fun w => Real.log (1+W w)
  have hLi (W : Ω → ℝ) (hm : Measurable W) (hn : ∀ w, 0 ≤ W w)
      (hi : Integrable W μ) : Integrable (L W) μ := by
    apply hi.mono ((measurable_const.add hm).log.aestronglyMeasurable)
    apply ae_of_all
    intro w
    have hln : 0 ≤ L W w := Real.log_nonneg (by linarith [hn w])
    change ‖L W w‖ ≤ ‖W w‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hln, abs_of_nonneg (hn w)]
    have h := Real.log_le_sub_one_of_pos (by linarith [hn w] : 0 < 1+W w)
    exact h.trans_eq (by ring)
  have hUiL := hLi U hUm hUn hUi
  have hViL := hLi V hVm hVn hVi
  have horder (w : Ω) : L U w ≤ L V w :=
    Real.log_le_log (by linarith [hUn w]) (by linarith [hUV w])
  have hlog (w : Ω) : L V w-L U w ≤ V w-U w := by
    exact (le_abs_self _).trans
      ((RareExcursionLogCoupling.log1p_control (hVn w) (hUn w)).trans_eq
        (abs_of_nonneg (sub_nonneg.mpr (hUV w))))
  have hmean := integral_mono (hViL.sub hUiL) (hVi.sub hUi) hlog
  change 0 ≤ (∫ w, L V w ∂μ) - (∫ w, L U w ∂μ) ∧
    (∫ w, L V w ∂μ) - (∫ w, L U w ∂μ) ≤ (r-q)*t/((1-r)*(1-q))
  exact ⟨sub_nonneg.mpr (integral_mono hUiL hViL horder),
    (by
      have hh := integral_sub hViL hUiL
      have hh' := integral_sub hVi hUi
      change (∫ w, L V w-L U w ∂μ) ≤ (∫ w, V w-U w ∂μ) at hmean
      rw [hh,hh'] at hmean
      exact hmean.trans hz)⟩

theorem physical_scaled_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hAm : ∀ i, Measurable (A i)) (hAn : ∀ i w, 0 ≤ A i w)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hAi : Integrable (A 0) μ) {a q : ℝ} (hAmean : (∫ w, A 0 w ∂μ) = q)
    (ha : 0 ≤ a) (hq : 0 < q) (hq1 : q < 1) (haq : a ≤ q) (hs : 2*a ≤ 1-q) :
    let B := fun i w => (1-a)⁻¹ * A i w
    let t := RareRawHMM.parameter a q
    let d := -Real.log (1-a) - ExcursionPhysicalLambda.stationaryRate μ B t
    |d + ExcursionPhysicalLambda.stationaryRate μ A t - q/(1-q)*t| ≤ 6*a^2/(1-q) := by
  dsimp only
  let B : ℕ → Ω → ℝ := fun i w => (1-a)⁻¹ * A i w
  let t := RareRawHMM.parameter a q
  have ha₁ : 0 < 1-a := by linarith
  have hq₁ : 0 < 1-q := by linarith
  have haq₁ : 0 < 1-a-q := by linarith
  have hB (i) : Measurable (B i) := measurable_const.mul (hAm i)
  have hAB (i w) : A i w ≤ B i w := by
    dsimp [B]
    nth_rw 1 [← one_mul (A i w)]
    exact mul_le_mul_of_nonneg_right (one_le_inv₀ ha₁ |>.2 (by linarith)) (hAn i w)
  have hBi : Integrable (B 0) μ := hAi.const_mul _
  have hiB : iIndepFun B μ :=
    hi.comp (fun _ z => (1-a)⁻¹*z) (fun _ => measurable_const.mul measurable_id)
  have hdB (i) : Measure.map (B i) μ = Measure.map (B 0) μ := by
    let f : ℝ → ℝ := fun z => (1-a)⁻¹*z
    have hf : Measurable f := measurable_const.mul measurable_id
    change Measure.map (f ∘ A i) μ = Measure.map (f ∘ A 0) μ
    rw [← Measure.map_map hf (hAm i), ← Measure.map_map hf (hAm 0), hd i]
  have hBmean : (∫ w, B 0 w ∂μ) = q/(1-a) := by
    rw [show B 0 = (fun w => (1-a)⁻¹ * A 0 w) from rfl, integral_const_mul, hAmean]
    ring
  have ht : t ∈ Icc 0 1 := by
    constructor
    · exact div_nonneg (mul_nonneg hq₁.le ha) (mul_nonneg hq.le ha₁.le)
    · exact (div_le_iff₀ (mul_pos hq ha₁)).2 (by linarith)
  have hR := shifted_rate_bound μ A B hAm hB hAn hAB hi hiB hd hdB hAi hBi
    (by rw [hAmean]; exact hq1) (by rw [hBmean]; exact (div_lt_one ha₁).2 (by linarith)) ht
  simp only [hAmean, hBmean] at hR
  have hdiff :
      (q/(1-a)-q)*t/((1-q/(1-a))*(1-q)) = a^2/((1-a)*(1-a-q)) := by
    dsimp [t,RareRawHMM.parameter]
    rw [show 1-q/(1-a) = (1-a-q)/(1-a) by field_simp]
    field_simp
    ring
  have hDr : a^2/((1-a)*(1-a-q)) ≤ 4*a^2/(1-q) := by
    rw [div_le_div_iff₀ (mul_pos ha₁ haq₁) hq₁]
    have h : (1-q) ≤ 4*((1-a)*(1-a-q)) := by
      nlinarith [mul_nonneg (show 0 ≤ (1-a)-1/2 by linarith)
        (show 0 ≤ (1-a-q)-(1-q)/2 by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg a)]
  have hlin : q/(1-q)*t = a/(1-a) := by
    dsimp [t,RareRawHMM.parameter]
    field_simp
  have hnorm : 0 ≤ a/(1-a) + Real.log (1-a) ∧
      a/(1-a) + Real.log (1-a) ≤ 2*a^2 := by
    constructor
    · have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr ha₁)
      rw [Real.log_inv, inv_eq_one_div] at hh
      have he : 1/(1-a)-1 = a/(1-a) := by field_simp; ring
      linarith
    · have hh := Real.log_le_sub_one_of_pos ha₁
      have he : a/(1-a)-a = a^2/(1-a) := by field_simp; ring
      have ha₂ : a^2/(1-a) ≤ 2*a^2 := by
        apply (div_le_iff₀ ha₁).2
        nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 2*(1-a) by linarith) (sq_nonneg a)]
      linarith
  change |-Real.log (1-a) - ExcursionPhysicalLambda.stationaryRate μ B t +
    ExcursionPhysicalLambda.stationaryRate μ A t - q/(1-q)*t| ≤ _
  rw [hlin]
  have he : -Real.log (1-a) - ExcursionPhysicalLambda.stationaryRate μ B t +
      ExcursionPhysicalLambda.stationaryRate μ A t - a/(1-a) =
    -(a/(1-a) + Real.log (1-a) +
      (ExcursionPhysicalLambda.stationaryRate μ B t - ExcursionPhysicalLambda.stationaryRate μ A t)) :=
    by ring
  rw [he,abs_neg,abs_of_nonneg (add_nonneg hnorm.1 hR.1)]
  calc
    _ ≤ 2*a^2 + 4*a^2/(1-q) := add_le_add hnorm.2 (hR.2.trans (hdiff.le.trans hDr))
    _ ≤ _ := by
      have hh : 2*a^2 ≤ 2*a^2/(1-q) := le_div_self (by positivity) (by linarith) (by linarith)
      calc
        _ ≤ 2*a^2/(1-q) + 4*a^2/(1-q) := add_le_add_left hh _
        _ = _ := by ring

end RareEntropyDrift
