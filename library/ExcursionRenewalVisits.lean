module

public import ExcursionRenewalLinear
public import ExcursionIncrement
public import ExcursionProdMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace ExcursionRenewalLinear
open ExcursionOccupationBound ExcursionPerpetuityAtRoot

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `Q_n^κ` restricted to `t Q_n ≤ 1`. -/
noncomputable def visit (A : ℕ → Ω → ℝ) (κ t : ℝ) (n : ℕ) (x : Ω) : ℝ :=
  if t * Q A n x ≤ 1 then (Q A n x)^κ else 0

/-- The renewal function at `log (1/t)`: the expected number of visits below that level of the
walk `log Q_n`, after weighting by `Q_n^κ`. -/
noncomputable def visits (μ : Measure Ω) (A : ℕ → Ω → ℝ) (κ t : ℝ) : ℝ :=
  ∑' n, ∫ x, visit A κ t n x ∂μ

noncomputable def low (κ s : ℝ) : ℝ := if s ≤ 1 then s^κ else 0

noncomputable def delta (μ : Measure Ω) (A : ℕ → Ω → ℝ) (κ : ℝ) : ℝ :=
  ∫ x, ExcursionIncrement.inc κ (perpetuity A x - 1) ∂μ

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Ω → ℝ} {κ : ℝ}

theorem inc_eq (κ w : ℝ) : ExcursionIncrement.inc κ (w - 1) = w^κ - (w-1)^κ := by
  unfold ExcursionIncrement.inc
  rw [add_sub_cancel]

theorem Root.inc_integrable (h : Root μ A κ) (hk1 : 1 ≤ κ) :
    Integrable (fun x => ExcursionIncrement.inc κ (perpetuity A x - 1)) μ := by
  have hp : 0 < κ - 1/2 := by linarith
  have hW := perpetuity_measurable A h.meas
  have hr := (Real.continuous_rpow_const h.pos.le).measurable
  apply ((h.moment hp (by linarith)).const_mul κ).mono'
  · unfold ExcursionIncrement.inc
    exact ((hr.comp (measurable_const.add (hW.sub measurable_const))).sub
      (hr.comp (hW.sub measurable_const))).aestronglyMeasurable
  · filter_upwards [h.one_le] with x hx
    have hb := ExcursionIncrement.bounded_supercritical hk1 (show 0 ≤ perpetuity A x - 1 by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    refine hb.2.trans ?_
    rw [add_sub_cancel]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) h.pos.le

theorem Root.one_le_delta (h : Root μ A κ) (hk1 : 1 ≤ κ) : 1 ≤ delta μ A κ := by
  have h1 : (∫ _, (1:ℝ) ∂μ) = 1 := by simp
  rw [← h1]
  apply integral_mono_ae (integrable_const _) (h.inc_integrable hk1)
  filter_upwards [h.one_le] with x hx
  have hs := Real.add_rpow_le_rpow_add (show (0:ℝ) ≤ 1 by norm_num)
    (show 0 ≤ perpetuity A x - 1 by linarith) hk1
  change 1 ≤ ExcursionIncrement.inc κ (perpetuity A x - 1)
  unfold ExcursionIncrement.inc
  rw [Real.one_rpow] at hs
  linarith

theorem capped_difference {κ s w : ℝ} (hk1 : 1 ≤ κ) (hs : 0 ≤ s) (hw : 1 ≤ w) :
    (min (s*w) 1)^κ - (min (s*(w-1)) 1)^κ ≤ s^κ * ExcursionIncrement.inc κ (w-1) ∧
    s^κ * ExcursionIncrement.inc κ (w-1) ≤
      ((min (s*w) 1)^κ - (min (s*(w-1)) 1)^κ) + κ * s^(κ+1/2) * w^(κ-1/2) := by
  have hk0 : 0 ≤ κ := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hx0 : 0 ≤ w-1 := by linarith
  have ha : 0 ≤ s*w := mul_nonneg hs hw0
  have hb : 0 ≤ s*(w-1) := mul_nonneg hs hx0
  have hba : s*(w-1) ≤ s*w := by nlinarith
  have hE : s^κ * ExcursionIncrement.inc κ (w-1) = (s*w)^κ - (s*(w-1))^κ := by
    rw [inc_eq, Real.mul_rpow hs hw0, Real.mul_rpow hs hx0]; ring
  have hpos : 0 ≤ κ * s^(κ+1/2) * w^(κ-1/2) := by positivity
  rw [hE]
  by_cases h1 : s*w ≤ 1
  · rw [min_eq_left h1, min_eq_left (hba.trans h1)]
    exact ⟨le_rfl, by linarith⟩
  · have h1' : 1 < s*w := not_le.mp h1
    rw [min_eq_right h1'.le, Real.one_rpow]
    constructor
    · by_cases h2 : s*(w-1) ≤ 1
      · rw [min_eq_left h2]
        have := Real.one_le_rpow h1'.le hk0
        linarith
      · rw [min_eq_right (not_le.mp h2).le, Real.one_rpow]
        have := Real.rpow_le_rpow hb hba hk0
        linarith
    · have h3 := rpow_sub_le hk1 hb hba
      have h4 : (min (s*(w-1)) 1)^κ ≤ 1 :=
        Real.rpow_le_one (le_min hb zero_le_one) (min_le_right _ _) hk0
      have hs0 : 0 < s := by
        rcases hs.eq_or_lt with h0 | h0
        · rw [← h0, zero_mul] at h1'; linarith
        · exact h0
      have hw' : 0 < w := by linarith
      have h5 : (s*w)^(κ-1) ≤ (s*w)^(κ-1/2) := Real.rpow_le_rpow_of_exponent_le h1'.le (by linarith)
      have h6 : κ * (s*w)^(κ-1) * (s*w - s*(w-1)) ≤ κ * s^(κ+1/2) * w^(κ-1/2) := by
        have h7 : s*w - s*(w-1) = s := by ring
        have h8 : s^(κ+1/2) = s^(κ-1/2) * s := by
          rw [← Real.rpow_add_one hs0.ne']; congr 1; ring
        rw [h7, h8]
        calc
          _ ≤ κ * (s*w)^(κ-1/2) * s := by gcongr
          _ = _ := by rw [Real.mul_rpow hs hw0]; ring
      linarith

theorem Root.forcing (h : Root μ A κ) (hk1 : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
      D μ A κ s ≤ ENNReal.ofReal (delta μ A κ) * ENNReal.ofReal (low κ s) + ENNReal.ofReal C * cap (κ+1/2) s ∧
      ENNReal.ofReal (delta μ A κ) * ENNReal.ofReal (low κ s) ≤ D μ A κ s + ENNReal.ofReal C * cap (κ+1/2) s ∧
      D μ A κ s ≤ ENNReal.ofReal (delta μ A κ * s^κ) := by
  let p := κ - 1/2
  have hp : 0 < p := by dsimp [p]; linarith
  have hpk : p < κ := by dsimp [p]; linarith
  let M := ∫ x, (perpetuity A x)^p ∂μ
  have hM : 0 ≤ M := by
    apply integral_nonneg_of_ae
    filter_upwards [h.one_le] with x hx
    exact Real.rpow_nonneg (by linarith) _
  have hk0 := h.pos
  have hΔ := h.one_le_delta hk1
  have hΔ0 : 0 ≤ delta μ A κ := by linarith
  have hW := perpetuity_measurable A h.meas
  have hinc : ∀ᵐ x ∂μ, 0 ≤ ExcursionIncrement.inc κ (perpetuity A x - 1) := by
    filter_upwards [h.one_le] with x hx
    exact (ExcursionIncrement.bounded_supercritical hk1 (by linarith)).1
  have hfull (s : ℝ) (hs : 0 ≤ s) :
      (∫⁻ x, ENNReal.ofReal (s^κ * ExcursionIncrement.inc κ (perpetuity A x - 1)) ∂μ) =
        ENNReal.ofReal (delta μ A κ * s^κ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((h.inc_integrable hk1).const_mul _), integral_const_mul,
      mul_comm]
    · rfl
    · filter_upwards [hinc] with x hx
      exact mul_nonneg (Real.rpow_nonneg hs _) hx
  have hup (s : ℝ) (hs : 0 ≤ s) : D μ A κ s ≤ ENNReal.ofReal (delta μ A κ * s^κ) := by
    rw [← hfull s hs]
    apply lintegral_mono_ae
    filter_upwards [h.one_le] with x hx
    exact ENNReal.ofReal_le_ofReal (capped_difference hk1 hs hx).1
  let C := κ*M+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun s hs => ⟨?_,?_,hup s hs⟩⟩
  · by_cases h1 : s ≤ 1
    · refine le_trans ?_ le_self_add
      rw [low, ite_eq_left h1, ← ENNReal.ofReal_mul hΔ0]
      exact hup s hs
    · refine le_trans ?_ le_add_self
      have h1' := (not_le.mp h1).le
      rw [cap, min_eq_right h1', Real.one_rpow, ENNReal.ofReal_one, mul_one]
      calc
        _ ≤ ∫⁻ _, ENNReal.ofReal 1 ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [h.one_le] with x hx
          apply ENNReal.ofReal_le_ofReal
          have h2 : 0 ≤ (min (s * (perpetuity A x - 1)) 1)^κ :=
            Real.rpow_nonneg (le_min (mul_nonneg hs (by linarith)) zero_le_one) _
          have h3 : (min (s * perpetuity A x) 1)^κ ≤ 1 :=
            Real.rpow_le_one (le_min (mul_nonneg hs (by linarith)) zero_le_one) (min_le_right _ _) hk0.le
          linarith
        _ = ENNReal.ofReal 1 := by simp
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by dsimp [C]; nlinarith)
  · by_cases h1 : s ≤ 1
    · rw [low, ite_eq_left h1, ← ENNReal.ofReal_mul hΔ0, ← hfull s hs]
      have hm2 : Measurable (fun x => ENNReal.ofReal (κ * s^(κ+1/2) * (perpetuity A x)^p)) :=
        (measurable_const.mul ((Real.continuous_rpow_const hp.le).measurable.comp hW)).ennreal_ofReal
      calc
        _ ≤ ∫⁻ x, ENNReal.ofReal ((min (s * perpetuity A x) 1)^κ - (min (s * (perpetuity A x - 1)) 1)^κ) +
            ENNReal.ofReal (κ * s^(κ+1/2) * (perpetuity A x)^p) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [h.one_le] with x hx
          exact (ENNReal.ofReal_le_ofReal (capped_difference hk1 hs hx).2).trans ENNReal.ofReal_add_le
        _ = D μ A κ s + ENNReal.ofReal (κ * s^(κ+1/2) * M) := by
          rw [lintegral_add_right _ hm2, ← integral_const_mul,
            ofReal_integral_eq_lintegral_ofReal ((h.moment hp hpk).const_mul _)]
          · rfl
          · filter_upwards [h.one_le] with x hx
            have := Real.rpow_nonneg (show 0 ≤ perpetuity A x by linarith) p
            have := Real.rpow_nonneg hs (κ+1/2)
            change 0 ≤ _
            positivity
        _ ≤ _ := by
          gcongr
          rw [cap, min_eq_left h1, ← ENNReal.ofReal_mul hC.le]
          apply ENNReal.ofReal_le_ofReal
          have := Real.rpow_nonneg hs (κ+1/2)
          dsimp [C]
          nlinarith
    · rw [low, ite_eq_right h1, ENNReal.ofReal_zero, mul_zero]
      exact zero_le

theorem visit_measurable (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) {κ : ℝ} (hk : 0 ≤ κ) (t : ℝ) (n : ℕ) :
    Measurable (visit A κ t n) :=
  Measurable.ite (measurableSet_le (measurable_const.mul (Q_measurable A hA n)) measurable_const)
    ((Real.continuous_rpow_const hk).measurable.comp (Q_measurable A hA n)) measurable_const

omit [MeasurableSpace Ω] in
theorem visit_nonneg (A : ℕ → Ω → ℝ) (ha : ∀ i x, 0 ≤ A i x) (κ t : ℝ) (n : ℕ) (x : Ω) :
    0 ≤ visit A κ t n x := by
  unfold visit
  split_ifs
  · exact Real.rpow_nonneg (Q_nonneg A ha n x) _
  · exact le_rfl

theorem Root.visit_integrable (h : Root μ A κ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Integrable (visit A κ t n) μ := by
  apply Integrable.of_bound (visit_measurable A h.meas h.pos.le t n).aestronglyMeasurable ((t⁻¹)^κ)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (visit_nonneg A h.nonneg κ t n x)]
  unfold visit
  split_ifs with h1
  · apply Real.rpow_le_rpow (Q_nonneg A h.nonneg n x) _ h.pos.le
    rw [← one_div, le_div_iff₀ ht, mul_comm]
    exact h1
  · positivity

/-- The linear problem: the truncated moment of `t X` is `Δ t^κ` times the renewal function, with a
bounded error in the scale `t^κ`. Every law with a root `κ ≥ 1` is covered. -/
theorem Root.linear_estimate (h : Root μ A κ) (hk1 : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      Summable (fun n => ∫ x, visit A κ t n x ∂μ) ∧
      |(∫ x, (min (t * (perpetuity A x - 1)) 1)^κ ∂μ) - delta μ A κ * (t^κ * visits μ A κ t)| ≤ C * t^κ := by
  obtain ⟨C,hC,hF⟩ := h.forcing hk1
  obtain ⟨K,hK,hocc⟩ := occupation_bound μ A h.meas h.nonneg h.indep h.same h.nontrivial
    h.pos (show κ < κ+1/2 by linarith) h.int h.root
  have hΔ := h.one_le_delta hk1
  let Δ := delta μ A κ
  have hΔ0 : 0 < Δ := by dsimp [Δ]; linarith
  refine ⟨Δ + C*K + C*K, by positivity, fun t ht => ?_⟩
  have htk : 0 < t^κ := Real.rpow_pos_of_pos ht _
  let E := ∑' n, ∫⁻ x, cap (κ+1/2) (t * Q A n x) ∂μ
  have hE : ENNReal.ofReal C * E ≤ ENNReal.ofReal (C*K*t^κ) := by
    rw [mul_assoc, ENNReal.ofReal_mul hC.le]
    exact mul_le_mul_right (hocc t ht.le) _
  let G := ∑' n, ∫⁻ x, ENNReal.ofReal (low κ (t * Q A n x)) ∂μ
  have hlow : Measurable (low κ) := Measurable.ite measurableSet_Iic
    (Real.continuous_rpow_const h.pos.le).measurable measurable_const
  have mQ (n) : Measurable (fun x => t * Q A n x) := measurable_const.mul (Q_measurable A h.meas n)
  have hS := h.series le_rfl ht.le
  have hU : Phi μ A κ t ≤ ENNReal.ofReal Δ * G + ENNReal.ofReal C * E := by
    rw [hS]
    simp only [G, E]
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun n => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (show Measurable (fun x => ENNReal.ofReal Δ * ENNReal.ofReal (low κ (t * Q A n x)))
        from ((hlow.comp (mQ n)).ennreal_ofReal).const_mul _)]
    exact lintegral_mono fun x => (hF _ (mul_nonneg ht.le (Q_nonneg A h.nonneg n x))).1
  have hL : ENNReal.ofReal Δ * G ≤ Phi μ A κ t + ENNReal.ofReal C * E := by
    rw [hS]
    simp only [G, E]
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun n => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (show Measurable (fun x => D μ A κ (t * Q A n x)) from
        (D_measurable μ A h.meas h.pos.le).comp (mQ n))]
    exact lintegral_mono fun x => (hF _ (mul_nonneg ht.le (Q_nonneg A h.nonneg n x))).2.1
  let I := ∫ x, (min (t * (perpetuity A x - 1)) 1)^κ ∂μ
  have hX := perpetuity_measurable A h.meas
  have hIn : ∀ᵐ x ∂μ, 0 ≤ (min (t * (perpetuity A x - 1)) 1)^κ := by
    filter_upwards [h.one_le] with x hx
    exact Real.rpow_nonneg (le_min (mul_nonneg ht.le (by linarith)) zero_le_one) _
  have hIi : Integrable (fun x => (min (t * (perpetuity A x - 1)) 1)^κ) μ := by
    apply Integrable.of_bound ((Real.continuous_rpow_const h.pos.le).measurable.comp
      ((measurable_const.mul (hX.sub measurable_const)).min measurable_const)).aestronglyMeasurable 1
    filter_upwards [h.one_le, hIn] with x hx hx'
    change ‖(min (t * (perpetuity A x - 1)) 1)^κ‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg hx']
    exact Real.rpow_le_one (le_min (mul_nonneg ht.le (by linarith)) zero_le_one) (min_le_right _ _) h.pos.le
  have hI0 : 0 ≤ I := integral_nonneg_of_ae hIn
  have hIe : (∫⁻ x, cap κ (t * (perpetuity A x - 1)) ∂μ) = ENNReal.ofReal I :=
    (ofReal_integral_eq_lintegral_ofReal hIi hIn).symm
  have hPhi := (h.equation h.pos.le ht.le).1
  rw [hIe] at hPhi
  have hD := (hF t ht.le).2.2
  have hterm (n) : (∫⁻ x, ENNReal.ofReal (low κ (t * Q A n x)) ∂μ) =
      ENNReal.ofReal (t^κ * ∫ x, visit A κ t n x ∂μ) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((h.visit_integrable ht n).const_mul _)
      (ae_of_all _ fun x => mul_nonneg htk.le (visit_nonneg A h.nonneg κ t n x))]
    refine lintegral_congr fun x => ?_
    congr 1
    unfold low visit
    split_ifs
    · exact Real.mul_rpow ht.le (Q_nonneg A h.nonneg n x)
    · rw [mul_zero]
  have hvn (n) : 0 ≤ t^κ * ∫ x, visit A κ t n x ∂μ :=
    mul_nonneg htk.le (integral_nonneg fun x => visit_nonneg A h.nonneg κ t n x)
  have hPhiT : Phi μ A κ t ≠ ⊤ := by
    rw [hPhi]
    exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD, ENNReal.ofReal_ne_top⟩
  have hGT : G ≠ ⊤ := by
    intro hG
    rw [hG, ENNReal.mul_top (by simpa using hΔ0), top_le_iff] at hL
    exact ENNReal.add_ne_top.mpr ⟨hPhiT, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE⟩ hL
  have hGe : G = ∑' n, ENNReal.ofReal (t^κ * ∫ x, visit A κ t n x ∂μ) := tsum_congr hterm
  have hsum : Summable (fun n => t^κ * ∫ x, visit A κ t n x ∂μ) := by
    have := ENNReal.summable_toReal (hGe ▸ hGT)
    simpa only [ENNReal.toReal_ofReal (hvn _)] using this
  have hG' : G = ENNReal.ofReal (t^κ * visits μ A κ t) := by
    rw [hGe, visits, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg hvn hsum]
  have hV0 : 0 ≤ t^κ * visits μ A κ t :=
    mul_nonneg htk.le (tsum_nonneg fun n => integral_nonneg fun x => visit_nonneg A h.nonneg κ t n x)
  refine ⟨(summable_mul_left_iff htk.ne').mp hsum, ?_⟩
  have hCK : 0 ≤ C*K*t^κ := by positivity
  have r1 : I ≤ Δ * (t^κ * visits μ A κ t) + C*K*t^κ := by
    have hh : ENNReal.ofReal I ≤ ENNReal.ofReal (Δ * (t^κ * visits μ A κ t) + C*K*t^κ) := by
      rw [ENNReal.ofReal_add (mul_nonneg hΔ0.le hV0) hCK, ENNReal.ofReal_mul hΔ0.le, ← hG']
      calc
        _ ≤ Phi μ A κ t := by rw [hPhi]; exact le_add_self
        _ ≤ _ := hU.trans (by gcongr)
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hΔ0.le hV0) hCK)).mp hh
  have r2 : Δ * (t^κ * visits μ A κ t) ≤ Δ*t^κ + I + C*K*t^κ := by
    have hh : ENNReal.ofReal (Δ * (t^κ * visits μ A κ t)) ≤ ENNReal.ofReal (Δ*t^κ + I + C*K*t^κ) := by
      rw [ENNReal.ofReal_add (by positivity) hCK, ENNReal.ofReal_add (by positivity) hI0,
        ENNReal.ofReal_mul hΔ0.le, ← hG']
      refine hL.trans ?_
      rw [hPhi]
      gcongr
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  change |I - Δ * (t^κ * visits μ A κ t)| ≤ _
  rw [abs_le]
  constructor <;> nlinarith [mul_pos hΔ0 htk]

/-- The renewal function tends to infinity as `t → 0`. -/
theorem Root.visits_atTop (h : Root μ A κ) (hk1 : 1 ≤ κ) :
    Tendsto (visits μ A κ) (𝓝[>] 0) atTop := by
  obtain ⟨C,_,hest⟩ := h.linear_estimate hk1
  have hQ (n : ℕ) : Integrable (fun x => (Q A n x)^κ) μ ∧ (∫ x, (Q A n x)^κ ∂μ) = 1 := by
    have hn := ExcursionNF.prod_integral_moment μ A h.meas h.nonneg h.indep h.same h.pos h.int n
    have hp (x : Ω) (m : ℕ) : RareExcursionComposition.prod (fun j => A j x) m = Q A m x := by
      induction m with
      | zero => simp [RareExcursionComposition.prod, Q]
      | succ m ih => rw [RareExcursionComposition.prod, ih, Q, Q, Finset.prod_range_succ, mul_comm]
    simpa only [hp, h.root, one_pow] using hn
  have hone (n : ℕ) : Tendsto (fun t => ∫ x, visit A κ t n x ∂μ) (𝓝[>] 0) (𝓝 1) := by
    rw [← (hQ n).2]
    apply tendsto_integral_filter_of_dominated_convergence (fun x => (Q A n x)^κ)
      (.of_forall fun t => (visit_measurable A h.meas h.pos.le t n).aestronglyMeasurable)
      (.of_forall fun t => ae_of_all _ fun x => ?_) (hQ n).1 (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (visit_nonneg A h.nonneg κ t n x)]
      unfold visit
      split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (Q_nonneg A h.nonneg n x) _
    · apply tendsto_const_nhds.congr'
      have hc : Tendsto (fun t : ℝ => t * Q A n x) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun t : ℝ => t * Q A n x) (𝓝 0) (𝓝 (0 * Q A n x)) :=
          tendsto_id.mul_const _
        rw [zero_mul] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      filter_upwards [hc.eventually (gt_mem_nhds one_pos)] with t ht
      rw [visit, ite_eq_left ht.le]
  rw [tendsto_atTop]
  intro b
  obtain ⟨N,hN⟩ := exists_nat_gt (b+1)
  have hs : Tendsto (fun t => ∑ n ∈ Finset.range N, ∫ x, visit A κ t n x ∂μ) (𝓝[>] 0) (𝓝 (N:ℝ)) := by
    simpa using tendsto_finsetSum (Finset.range N) (fun n _ => hone n)
  filter_upwards [hs.eventually (lt_mem_nhds (show b < (N:ℝ) by linarith)), self_mem_nhdsWithin] with t h1 h2
  refine h1.le.trans ?_
  exact (hest t h2).1.sum_le_tsum _
    (fun n _ => integral_nonneg fun x => visit_nonneg A h.nonneg κ t n x)

end ExcursionRenewalLinear
