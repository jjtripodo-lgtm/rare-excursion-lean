module

public import ExcursionRenewalLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace ExcursionRenewalLinear
open ExcursionOccupationBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : ℕ → Ω → ℝ} {κ : ℝ}

/-- Two-sided iteration of a one-step comparison with an error term. -/
theorem iterate_error (h : Root μ A κ) (g₁ g₂ w : ℝ → ℝ≥0∞) (m₁ : Measurable g₁)
    (mw : Measurable w) (hs : ∀ s, 0 ≤ s → g₁ s + ∫⁻ y, w (s * A 0 y) ∂μ ≤ w s + g₂ s)
    {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∫⁻ x, g₁ (t * Q A n x) ∂μ) + ∫⁻ x, w (t * Q A N x) ∂μ ≤
      w t + ∑ n ∈ Finset.range N, ∫⁻ x, g₂ (t * Q A n x) ∂μ := by
  have mQ (n) : Measurable (fun x => t * Q A n x) := measurable_const.mul (Q_measurable A h.meas n)
  induction N with
  | zero => simp [Q]
  | succ N ih =>
    have h1 : (∫⁻ x, g₁ (t * Q A N x) ∂μ) + ∫⁻ x, w (t * Q A (N+1) x) ∂μ ≤
        (∫⁻ x, w (t * Q A N x) ∂μ) + ∫⁻ x, g₂ (t * Q A N x) ∂μ := by
      rw [fresh_step μ A h.meas h.indep h.same w mw t N,
        ← lintegral_add_left (show Measurable (fun x => g₁ (t * Q A N x)) from m₁.comp (mQ N)),
        ← lintegral_add_left (show Measurable (fun x => w (t * Q A N x)) from mw.comp (mQ N))]
      exact lintegral_mono fun x => hs _ (mul_nonneg ht (Q_nonneg A h.nonneg N x))
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    calc
      _ ≤ (∑ n ∈ Finset.range N, ∫⁻ x, g₁ (t * Q A n x) ∂μ) +
          ((∫⁻ x, w (t * Q A N x) ∂μ) + ∫⁻ x, g₂ (t * Q A N x) ∂μ) := by gcongr
      _ = ((∑ n ∈ Finset.range N, ∫⁻ x, g₁ (t * Q A n x) ∂μ) + ∫⁻ x, w (t * Q A N x) ∂μ) +
          ∫⁻ x, g₂ (t * Q A N x) ∂μ := by rw [add_assoc]
      _ ≤ (w t + ∑ n ∈ Finset.range N, ∫⁻ x, g₂ (t * Q A n x) ∂μ) + ∫⁻ x, g₂ (t * Q A N x) ∂μ := by gcongr
      _ = _ := by rw [add_assoc]

/-- The reverse iteration. -/
theorem iterate_lower (h : Root μ A κ) (g w : ℝ → ℝ≥0∞) (mg : Measurable g)
    (mw : Measurable w) (hs : ∀ s, 0 ≤ s → w s ≤ g s + ∫⁻ y, w (s * A 0 y) ∂μ)
    {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    w t ≤ (∑ n ∈ Finset.range N, ∫⁻ x, g (t * Q A n x) ∂μ) + ∫⁻ x, w (t * Q A N x) ∂μ := by
  have mQ (n) : Measurable (fun x => t * Q A n x) := measurable_const.mul (Q_measurable A h.meas n)
  induction N with
  | zero => simp [Q]
  | succ N ih =>
    refine ih.trans ?_
    rw [Finset.sum_range_succ, add_assoc, fresh_step μ A h.meas h.indep h.same w mw t N,
      ← lintegral_add_left (show Measurable (fun x => g (t * Q A N x)) from mg.comp (mQ N))]
    gcongr with x
    exact hs _ (mul_nonneg ht (Q_nonneg A h.nonneg N x))

/-- `s^p` above level one. -/
noncomputable def high (p s : ℝ) : ℝ≥0∞ := if 1 < s then ENNReal.ofReal (s^p) else 0

theorem high_measurable {p : ℝ} (hp : 0 ≤ p) : Measurable (high p) :=
  Measurable.ite measurableSet_Ioi (Real.continuous_rpow_const hp).measurable.ennreal_ofReal measurable_const

/-- Weighted visits above level one. -/
theorem Root.high_sum (h : Root μ A κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      (∑' n, ∫⁻ x, high (κ/2) (t * Q A n x) ∂μ) ≤ ENNReal.ofReal (C * t^κ) := by
  have hk := h.pos
  have hp : 0 < κ/2 := half_pos hk
  have hpk : κ/2 < κ := half_lt_self hk
  obtain ⟨hpi,hpm⟩ := ExcursionStrictMoment.subroot (A 0) (h.meas 0) (h.nonneg 0) h.nontrivial hp hpk
    h.int h.root
  let m := ∫ x, (A 0 x)^(κ/2) ∂μ
  have hm0 : 0 ≤ m := integral_nonneg fun x => Real.rpow_nonneg (h.nonneg 0 x) _
  have hc : 0 < 1 - m := sub_pos.mpr hpm
  refine ⟨(1-m)⁻¹, inv_pos.mpr hc, fun t ht => ?_⟩
  let g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (1-m) * high (κ/2) s
  let w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (min (s^κ) (s^(κ/2)))
  have hg : Measurable g := (high_measurable hp.le).const_mul _
  have hw : Measurable w := ((Real.continuous_rpow_const hk.le).measurable.min
    (Real.continuous_rpow_const hp.le).measurable).ennreal_ofReal
  have pow_int (q s : ℝ) (hs : 0 ≤ s) (hqi : Integrable (fun x => (A 0 x)^q) μ) :
      (∫⁻ y, ENNReal.ofReal ((s * A 0 y)^q) ∂μ) = ENNReal.ofReal (s^q * ∫ x, (A 0 x)^q ∂μ) := by
    simp only [Real.mul_rpow hs (h.nonneg 0 _)]
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hqi.const_mul _)
      (ae_of_all _ fun x => mul_nonneg (Real.rpow_nonneg hs _) (Real.rpow_nonneg (h.nonneg 0 x) _))]
  have hstep (s : ℝ) (hs : 0 ≤ s) : g s + ∫⁻ y, w (s * A 0 y) ∂μ ≤ w s := by
    by_cases h1 : 1 < s
    · have hle : (∫⁻ y, w (s * A 0 y) ∂μ) ≤ ENNReal.ofReal (s^(κ/2) * m) := by
        rw [← pow_int _ s hs hpi]
        exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (min_le_right _ _)
      have hsp : 0 ≤ s^(κ/2) := Real.rpow_nonneg hs _
      simp only [g, w, high, ite_eq_left h1]
      rw [min_eq_right (Real.rpow_le_rpow_of_exponent_le h1.le hpk.le), ← ENNReal.ofReal_mul hc.le]
      refine (add_le_add le_rfl hle).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    · have := comparison_step μ (A 0) (h.nonneg 0) hp hpk h.int h.root hpi hpm hs
      simpa only [g, w, high, ite_eq_right h1, mul_zero] using this
  have hb := iterate_bound μ A h.meas h.nonneg h.indep h.same g w hg hw hstep ht
  have he (n : ℕ) : (∫⁻ x, g (t * Q A n x) ∂μ) =
      ENNReal.ofReal (1-m) * ∫⁻ x, high (κ/2) (t * Q A n x) ∂μ :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  simp only [he, ENNReal.tsum_mul_left] at hb
  have hc0 : ENNReal.ofReal (1-m) ≠ 0 := by simpa using hc
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), ENNReal.ofReal_inv_of_pos hc,
    ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hb.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))

/-- `s^κ (b - log s)^+`, the comparison function for the size of the renewal function. -/
noncomputable def ramp (κ b s : ℝ) : ℝ := s^κ * max (b - Real.log s) 0

theorem ramp_nonneg {κ b s : ℝ} (hs : 0 ≤ s) : 0 ≤ ramp κ b s :=
  mul_nonneg (Real.rpow_nonneg hs _) (le_max_right _ _)

theorem ramp_measurable {κ : ℝ} (hk : 0 ≤ κ) (b : ℝ) : Measurable (ramp κ b) :=
  (Real.continuous_rpow_const hk).measurable.mul
    ((measurable_const.sub Real.measurable_log).max measurable_const)

/-- Tilted mean of the step capped at `b`. -/
noncomputable def meanCap (μ : Measure Ω) (A : ℕ → Ω → ℝ) (κ b : ℝ) : ℝ :=
  ∫ x, (A 0 x)^κ * min (Real.log (A 0 x)) b ∂μ

theorem neg_log_bound {κ a : ℝ} (hk : 0 < κ) (ha : 0 ≤ a) :
    a^κ * max (-Real.log a) 0 ≤ (2/κ) * a^(κ/2) := by
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow hk.ne', Real.zero_rpow (half_pos hk).ne', zero_mul, mul_zero]
  · have hp := half_pos hk
    have h1 : max (-Real.log a) 0 ≤ (a⁻¹)^(κ/2)/(κ/2) := by
      apply max_le
      · rw [← Real.log_inv]
        exact Real.log_le_rpow_div (inv_nonneg.mpr ha) hp
      · positivity
    calc
      _ ≤ a^κ * ((a⁻¹)^(κ/2)/(κ/2)) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha _)
      _ = _ := by
        have h2 : a^κ = a^(κ/2) * a^(κ/2) := by rw [← Real.rpow_add h0]; congr 1; ring
        have h3 : a^(κ/2) * (a^(κ/2))⁻¹ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos h0 _).ne'
        rw [h2, Real.inv_rpow ha]
        calc
          _ = (2/κ) * a^(κ/2) * (a^(κ/2) * (a^(κ/2))⁻¹) := by field_simp
          _ = _ := by rw [h3, mul_one]

theorem Root.half (h : Root μ A κ) : Integrable (fun x => (A 0 x)^(κ/2)) μ ∧ (∫ x, (A 0 x)^(κ/2) ∂μ) < 1 :=
  ExcursionStrictMoment.subroot (A 0) (h.meas 0) (h.nonneg 0) h.nontrivial (half_pos h.pos)
    (half_lt_self h.pos) h.int h.root

theorem Root.meanCap_integrable (h : Root μ A κ) (b : ℝ) :
    Integrable (fun x => (A 0 x)^κ * min (Real.log (A 0 x)) b) μ := by
  have hm : Measurable (fun x => (A 0 x)^κ * min (Real.log (A 0 x)) b) :=
    ((Real.continuous_rpow_const h.pos.le).measurable.comp (h.meas 0)).mul
      ((Real.measurable_log.comp (h.meas 0)).min measurable_const)
  apply ((h.int.const_mul |b|).add (h.half.1.const_mul (2/κ))).mono' hm.aestronglyMeasurable
  filter_upwards with x
  have ha := h.nonneg 0 x
  have hak := Real.rpow_nonneg ha κ
  have h1 := neg_log_bound h.pos ha
  have h2 : |min (Real.log (A 0 x)) b| ≤ |b| + max (-Real.log (A 0 x)) 0 := by
    rw [abs_le]
    constructor
    · have := neg_abs_le b
      have := le_max_left (-Real.log (A 0 x)) 0
      have := le_max_right (-Real.log (A 0 x)) 0
      have := abs_nonneg b
      apply le_min <;> linarith
    · exact (min_le_right _ _).trans ((le_abs_self b).trans (by linarith [le_max_right (-Real.log (A 0 x)) 0]))
  change ‖(A 0 x)^κ * min (Real.log (A 0 x)) b‖ ≤ |b| * (A 0 x)^κ + 2/κ * (A 0 x)^(κ/2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hak]
  calc
    _ ≤ (A 0 x)^κ * (|b| + max (-Real.log (A 0 x)) 0) := mul_le_mul_of_nonneg_left h2 hak
    _ ≤ _ := by linarith

theorem Root.ramp_step (h : Root μ A κ) (b s : ℝ) (hs : 0 < s) :
    (∫⁻ y, ENNReal.ofReal (ramp κ b (s * A 0 y)) ∂μ) =
      ENNReal.ofReal (s^κ * ∫ y, (A 0 y)^κ * max (b - Real.log s - Real.log (A 0 y)) 0 ∂μ) ∧
    Integrable (fun y => (A 0 y)^κ * max (b - Real.log s - Real.log (A 0 y)) 0) μ := by
  have hm : Measurable (fun y => (A 0 y)^κ * max (b - Real.log s - Real.log (A 0 y)) 0) :=
    ((Real.continuous_rpow_const h.pos.le).measurable.comp (h.meas 0)).mul
      ((measurable_const.sub (Real.measurable_log.comp (h.meas 0))).max measurable_const)
  have hI : Integrable (fun y => (A 0 y)^κ * max (b - Real.log s - Real.log (A 0 y)) 0) μ := by
    apply ((h.int.const_mul |b - Real.log s|).add (h.half.1.const_mul (2/κ))).mono' hm.aestronglyMeasurable
    filter_upwards with x
    have ha := h.nonneg 0 x
    have hak := Real.rpow_nonneg ha κ
    have h1 := neg_log_bound h.pos ha
    have h2 : max (b - Real.log s - Real.log (A 0 x)) 0 ≤ |b - Real.log s| + max (-Real.log (A 0 x)) 0 := by
      apply max_le
      · linarith [le_abs_self (b - Real.log s), le_max_left (-Real.log (A 0 x)) 0]
      · linarith [abs_nonneg (b - Real.log s), le_max_right (-Real.log (A 0 x)) 0]
    change ‖(A 0 x)^κ * max (b - Real.log s - Real.log (A 0 x)) 0‖ ≤
      |b - Real.log s| * (A 0 x)^κ + 2/κ * (A 0 x)^(κ/2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hak (le_max_right _ _))]
    calc
      _ ≤ (A 0 x)^κ * (|b - Real.log s| + max (-Real.log (A 0 x)) 0) := mul_le_mul_of_nonneg_left h2 hak
      _ ≤ _ := by linarith
  refine ⟨?_, hI⟩
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hI.const_mul _)
    (ae_of_all _ fun y => mul_nonneg (Real.rpow_nonneg hs.le _)
      (mul_nonneg (Real.rpow_nonneg (h.nonneg 0 y) _) (le_max_right _ _)))]
  refine lintegral_congr fun y => ?_
  congr 1
  unfold ramp
  rcases (h.nonneg 0 y).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, Real.zero_rpow h.pos.ne', zero_mul, zero_mul, mul_zero]
  · rw [Real.mul_rpow hs.le h0.le, Real.log_mul hs.ne' h0.ne', mul_assoc]
    congr 3
    ring

theorem Root.tilt_split (h : Root μ A κ) {y b : ℝ} (hy : 0 ≤ y) :
    (∫ x, (A 0 x)^κ * max (y - Real.log (A 0 x)) 0 ∂μ) = y - meanCap μ A κ y ∧
    (0 ≤ b → (∫ x, (A 0 x)^κ * max (y + b - Real.log (A 0 x)) 0 ∂μ) ≤ y + b - meanCap μ A κ b) := by
  have hi (c : ℝ) : Integrable (fun x => (A 0 x)^κ * max (c - Real.log (A 0 x)) 0) μ := by
    have := (h.ramp_step c 1 one_pos).2
    simpa only [Real.log_one, sub_zero] using this
  constructor
  · have he (x : Ω) : (A 0 x)^κ * max (y - Real.log (A 0 x)) 0 =
        y * (A 0 x)^κ - (A 0 x)^κ * min (Real.log (A 0 x)) y := by
      have : max (y - Real.log (A 0 x)) 0 = y - min (Real.log (A 0 x)) y := by
        rcases le_total (Real.log (A 0 x)) y with h1 | h1
        · rw [min_eq_left h1, max_eq_left (by linarith)]
        · rw [min_eq_right h1, max_eq_right (by linarith), sub_self]
      rw [this]; ring
    simp only [he]
    rw [integral_sub (h.int.const_mul _) (h.meanCap_integrable y), integral_const_mul, h.root, mul_one]
    rfl
  · intro _
    have hr : y + b - meanCap μ A κ b =
        ∫ x, ((y+b) * (A 0 x)^κ - (A 0 x)^κ * min (Real.log (A 0 x)) b) ∂μ := by
      rw [integral_sub (h.int.const_mul _) (h.meanCap_integrable b), integral_const_mul, h.root, mul_one]
      rfl
    rw [hr]
    apply integral_mono (hi _) ((h.int.const_mul _).sub (h.meanCap_integrable b))
    intro x
    have hak := Real.rpow_nonneg (h.nonneg 0 x) κ
    have : max (y + b - Real.log (A 0 x)) 0 ≤ y + b - min (Real.log (A 0 x)) b := by
      apply max_le
      · linarith [min_le_left (Real.log (A 0 x)) b]
      · linarith [min_le_right (Real.log (A 0 x)) b]
    change (A 0 x)^κ * _ ≤ (y+b) * (A 0 x)^κ - (A 0 x)^κ * _
    nlinarith [mul_le_mul_of_nonneg_left this hak]

/-- Mean of the downward steps, up to a constant. -/
noncomputable def down (μ : Measure Ω) (A : ℕ → Ω → ℝ) (κ : ℝ) : ℝ := (2/κ) * ∫ x, (A 0 x)^(κ/2) ∂μ

omit [IsProbabilityMeasure μ] in
theorem Root.down_nonneg (h : Root μ A κ) : 0 ≤ down μ A κ :=
  mul_nonneg (by have := h.pos; positivity) (integral_nonneg fun x => Real.rpow_nonneg (h.nonneg 0 x) _)

theorem Root.tilt_general (h : Root μ A κ) (c : ℝ) :
    (∫ x, (A 0 x)^κ * max (c - Real.log (A 0 x)) 0 ∂μ) ≤ max c 0 + down μ A κ ∧
    (∫ x, (A 0 x)^κ * max (c - Real.log (A 0 x)) 0 ∂μ) ≤ Real.exp (c*(κ/2)) * down μ A κ := by
  have hk := h.pos
  have hi : Integrable (fun x => (A 0 x)^κ * max (c - Real.log (A 0 x)) 0) μ := by
    have := (h.ramp_step c 1 one_pos).2
    simpa only [Real.log_one, sub_zero] using this
  constructor
  · have hr : max c 0 + down μ A κ = ∫ x, (max c 0 * (A 0 x)^κ + (2/κ) * (A 0 x)^(κ/2)) ∂μ := by
      rw [integral_add (h.int.const_mul _) (h.half.1.const_mul _), integral_const_mul, integral_const_mul,
        h.root, mul_one]
      rfl
    rw [hr]
    apply integral_mono hi ((h.int.const_mul _).add (h.half.1.const_mul _))
    intro x
    have ha := h.nonneg 0 x
    have hak := Real.rpow_nonneg ha κ
    have h1 := neg_log_bound hk ha
    have h2 : max (c - Real.log (A 0 x)) 0 ≤ max c 0 + max (-Real.log (A 0 x)) 0 := by
      apply max_le
      · linarith [le_max_left c 0, le_max_left (-Real.log (A 0 x)) 0]
      · linarith [le_max_right c 0, le_max_right (-Real.log (A 0 x)) 0]
    change (A 0 x)^κ * _ ≤ max c 0 * (A 0 x)^κ + (2/κ) * (A 0 x)^(κ/2)
    nlinarith [mul_le_mul_of_nonneg_left h2 hak]
  · have hr : Real.exp (c*(κ/2)) * down μ A κ =
        ∫ x, Real.exp (c*(κ/2)) * ((2/κ) * (A 0 x)^(κ/2)) ∂μ := by
      rw [integral_const_mul, integral_const_mul]; rfl
    rw [hr]
    apply integral_mono hi ((h.half.1.const_mul _).const_mul _)
    intro x
    have ha := h.nonneg 0 x
    change (A 0 x)^κ * max (c - Real.log (A 0 x)) 0 ≤ Real.exp (c*(κ/2)) * ((2/κ) * (A 0 x)^(κ/2))
    rcases ha.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hk.ne', Real.zero_rpow (half_pos hk).ne', zero_mul, mul_zero, mul_zero]
    · have hz : 0 ≤ A 0 x / Real.exp c := by positivity
      have h1 := neg_log_bound hk hz
      have hce : 0 < Real.exp c := Real.exp_pos c
      rw [Real.log_div h0.ne' hce.ne', Real.log_exp, Real.div_rpow ha hce.le, Real.div_rpow ha hce.le,
        ← Real.exp_mul, ← Real.exp_mul] at h1
      have h2 : -(Real.log (A 0 x) - c) = c - Real.log (A 0 x) := by ring
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (c*κ)).le
      have h4 : Real.exp (c*κ) = Real.exp (c*(κ/2)) * Real.exp (c*(κ/2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h5 : Real.exp (c*κ) * ((A 0 x)^κ / Real.exp (c*κ) * max (c - Real.log (A 0 x)) 0) =
          (A 0 x)^κ * max (c - Real.log (A 0 x)) 0 := by
        field_simp
      have h6 : Real.exp (c*κ) * (2/κ * ((A 0 x)^(κ/2) / Real.exp (c*(κ/2)))) =
          Real.exp (c*(κ/2)) * ((2/κ) * (A 0 x)^(κ/2)) := by
        rw [h4]; field_simp
      rw [h5, h6] at h3
      exact h3

/-- Error term above level one: `m` unit cells and a tail. -/
noncomputable def cellError (κ : ℝ) (m : ℕ) (s : ℝ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range m, ENNReal.ofReal (Real.exp (κ/2) * Real.exp (κ*j)) * high (κ/2) (Real.exp (-(j:ℝ)) * s)) +
    ENNReal.ofReal (Real.exp (κ*m)) * high (κ/2) (Real.exp (-(m:ℝ)) * s)

theorem cellError_measurable {κ : ℝ} (hk : 0 ≤ κ) (m : ℕ) : Measurable (cellError κ m) := by
  have hh := high_measurable (div_nonneg hk zero_le_two)
  have h1 (c : ℝ) : Measurable (fun s : ℝ => high (κ/2) (c * s)) := hh.comp (measurable_const.mul measurable_id)
  exact (Finset.measurable_fun_sum _ fun j _ => (h1 _).const_mul _).add ((h1 _).const_mul _)

theorem cell_cover {κ s : ℝ} (hk : 0 < κ) (hs : 1 < s) (m : ℕ) :
    (s ≤ Real.exp m → ENNReal.ofReal (s^κ) ≤ cellError κ m s) ∧
    (Real.exp m < s → ENNReal.ofReal (Real.exp (m*(κ/2)) * s^(κ/2)) ≤ cellError κ m s) := by
  have hs0 : 0 < s := by linarith
  constructor
  · intro hsm
    have hl0 : 0 < Real.log s := Real.log_pos hs
    have hlm : Real.log s ≤ m := by
      rw [← Real.log_exp (m:ℝ)]; exact Real.log_le_log hs0 hsm
    let j := ⌈Real.log s⌉₊ - 1
    have hc1 : 1 ≤ ⌈Real.log s⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hl0).ne'
    have hj1 : (j:ℝ) + 1 = ⌈Real.log s⌉₊ := by
      have : j + 1 = ⌈Real.log s⌉₊ := Nat.sub_add_cancel hc1
      exact_mod_cast this
    have hjm : j < m := by
      have : ⌈Real.log s⌉₊ ≤ m := Nat.ceil_le.mpr hlm
      omega
    have hjl : (j:ℝ) < Real.log s := by
      have := Nat.ceil_lt_add_one hl0.le
      linarith
    have hju : Real.log s ≤ j + 1 := by rw [hj1]; exact Nat.le_ceil _
    refine le_trans ?_ (le_self_add.trans' (Finset.single_le_sum (f := fun j : ℕ =>
      ENNReal.ofReal (Real.exp (κ/2) * Real.exp (κ*j)) * high (κ/2) (Real.exp (-(j:ℝ)) * s))
      (fun _ _ => zero_le) (Finset.mem_range.mpr hjm)))
    have hse : s = Real.exp (Real.log s) := (Real.exp_log hs0).symm
    have h1 : 1 < Real.exp (-(j:ℝ)) * s := by
      conv_rhs => rw [hse, ← Real.exp_add]
      exact Real.one_lt_exp_iff.mpr (by linarith)
    simp only [high, ite_eq_left h1]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have e1 : s^κ = Real.exp (Real.log s * κ) := Real.rpow_def_of_pos hs0 κ
    have e2 : (Real.exp (-(j:ℝ)) * s)^(κ/2) = Real.exp ((Real.log s - j)*(κ/2)) := by
      conv_lhs => rw [hse, ← Real.exp_add, ← Real.exp_mul]
      congr 1; ring
    rw [e1, e2, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  · intro hsm
    refine le_trans ?_ le_add_self
    have hse : s = Real.exp (Real.log s) := (Real.exp_log hs0).symm
    have hl : (m:ℝ) < Real.log s := by
      rw [← Real.log_exp (m:ℝ)]; exact Real.log_lt_log (Real.exp_pos _) hsm
    have h1 : 1 < Real.exp (-(m:ℝ)) * s := by
      conv_rhs => rw [hse, ← Real.exp_add]
      exact Real.one_lt_exp_iff.mpr (by linarith)
    simp only [high, ite_eq_left h1]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    have e2 : (Real.exp (-(m:ℝ)) * s)^(κ/2) = Real.exp ((Real.log s - m)*(κ/2)) := by
      conv_lhs => rw [hse, ← Real.exp_add, ← Real.exp_mul]
      congr 1; ring
    rw [e2, Real.rpow_def_of_pos hs0, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring

omit [IsProbabilityMeasure μ] in
theorem Root.cell_sum (h : Root μ A κ) {C t : ℝ} (hC : 0 < C)
    (hH : ∀ t : ℝ, 0 ≤ t → (∑' n, ∫⁻ x, high (κ/2) (t * Q A n x) ∂μ) ≤ ENNReal.ofReal (C * t^κ))
    (ht : 0 ≤ t) (m : ℕ) :
    (∑' n, ∫⁻ x, cellError κ m (t * Q A n x) ∂μ) ≤
      ENNReal.ofReal (C * Real.exp (κ/2) * (m+1) * t^κ) := by
  have hk := h.pos
  have hh := high_measurable (half_pos hk).le
  have hm (c : ℝ) (n : ℕ) : Measurable (fun x => high (κ/2) (c * (t * Q A n x))) :=
    hh.comp (measurable_const.mul (measurable_const.mul (Q_measurable A h.meas n)))
  have hterm (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : d * c^κ ≤ Real.exp (κ/2)) :
      (∑' n, ∫⁻ x, ENNReal.ofReal d * high (κ/2) (c * (t * Q A n x)) ∂μ) ≤
        ENNReal.ofReal (C * Real.exp (κ/2) * t^κ) := by
    simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.tsum_mul_left, ← mul_assoc]
    refine (mul_le_mul_right (hH (c*t) (mul_nonneg hc ht)) _).trans ?_
    rw [← ENNReal.ofReal_mul hd]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow hc ht]
    have h1 := mul_le_mul_of_nonneg_right hcd (mul_nonneg hC.le (Real.rpow_nonneg ht κ))
    calc
      _ = d * c^κ * (C * t^κ) := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  have he (j : ℕ) : Real.exp (κ*j) * (Real.exp (-(j:ℝ)))^κ = 1 := by
    rw [← Real.exp_mul, ← Real.exp_add]
    simp [mul_comm]
  unfold cellError
  have hs (n : ℕ) : (∫⁻ x, ((∑ j ∈ Finset.range m, ENNReal.ofReal (Real.exp (κ/2) * Real.exp (κ*j)) *
        high (κ/2) (Real.exp (-(j:ℝ)) * (t * Q A n x))) +
        ENNReal.ofReal (Real.exp (κ*m)) * high (κ/2) (Real.exp (-(m:ℝ)) * (t * Q A n x))) ∂μ) =
      (∑ j ∈ Finset.range m, ∫⁻ x, ENNReal.ofReal (Real.exp (κ/2) * Real.exp (κ*j)) *
        high (κ/2) (Real.exp (-(j:ℝ)) * (t * Q A n x)) ∂μ) +
        ∫⁻ x, ENNReal.ofReal (Real.exp (κ*m)) * high (κ/2) (Real.exp (-(m:ℝ)) * (t * Q A n x)) ∂μ := by
    rw [lintegral_add_right _ ((hm _ n).const_mul _), lintegral_finsetSum _ (fun j _ => (hm _ n).const_mul _)]
  simp only [hs]
  rw [tsum_add, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  have hb : ∀ j ∈ Finset.range m, (∑' n, ∫⁻ x, ENNReal.ofReal (Real.exp (κ/2) * Real.exp (κ*j)) *
      high (κ/2) (Real.exp (-(j:ℝ)) * (t * Q A n x)) ∂μ) ≤ ENNReal.ofReal (C * Real.exp (κ/2) * t^κ) :=
    fun j _ => hterm _ _ (Real.exp_pos _).le (by positivity) (by rw [mul_assoc, he, mul_one])
  have hl := hterm (Real.exp (-(m:ℝ))) (Real.exp (κ*m)) (Real.exp_pos _).le (Real.exp_pos _).le
    (by rw [he]; exact Real.one_le_exp (half_pos hk).le)
  refine (add_le_add (Finset.sum_le_sum hb) hl).trans_eq ?_
  have hz : 0 ≤ C * Real.exp (κ/2) * t^κ := by have := Real.rpow_nonneg ht κ; positivity
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hz) hz]
  congr 1; ring

/-- Expected visits as an extended real. -/
theorem Root.low_sum (h : Root μ A κ) (hk1 : 1 ≤ κ) {t : ℝ} (ht : 0 < t) :
    (∑' n, ∫⁻ x, ENNReal.ofReal (low κ (t * Q A n x)) ∂μ) = ENNReal.ofReal (t^κ * visits μ A κ t) := by
  have htk : 0 < t^κ := Real.rpow_pos_of_pos ht _
  obtain ⟨_,_,hest⟩ := h.linear_estimate hk1
  have hsum := (hest t ht).1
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
  rw [tsum_congr hterm, visits, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg hvn (hsum.mul_left _)]

omit [IsProbabilityMeasure μ] in
theorem Root.visits_nonneg (h : Root μ A κ) (t : ℝ) : 0 ≤ visits μ A κ t :=
  tsum_nonneg fun n => integral_nonneg fun x => visit_nonneg A h.nonneg κ t n x

theorem low_measurable {κ : ℝ} (hk : 0 ≤ κ) : Measurable (low κ) :=
  Measurable.ite measurableSet_Iic (Real.continuous_rpow_const hk).measurable measurable_const

/-- Upper bound for the renewal function, for every law and every cap. -/
theorem Root.visits_upper (h : Root μ A κ) (hk1 : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ b : ℝ, 0 ≤ b → 0 ≤ meanCap μ A κ b →
      meanCap μ A κ b * visits μ A κ t ≤ Real.log t⁻¹ + b + C * (b+2) := by
  have hk := h.pos
  obtain ⟨C,hC,hH⟩ := h.high_sum
  let ν := down μ A κ
  have hν : 0 ≤ ν := h.down_nonneg
  refine ⟨ν * (C * Real.exp (κ/2)) + 1, by positivity, fun t ht b hb hM => ?_⟩
  let M := meanCap μ A κ b
  let m := ⌈b⌉₊
  have hbm : b ≤ m := Nat.le_ceil b
  have hmb : (m:ℝ) ≤ b+1 := (Nat.ceil_lt_add_one hb).le
  have htk : 0 < t^κ := Real.rpow_pos_of_pos ht.1 _
  have hL : 0 ≤ Real.log t⁻¹ := Real.log_nonneg ((one_le_inv₀ ht.1).mpr ht.2)
  let g₁ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal M * ENNReal.ofReal (low κ s)
  let g₂ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal ν * cellError κ m s
  let w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (ramp κ b s)
  have m₁ : Measurable g₁ := (low_measurable hk.le).ennreal_ofReal.const_mul _
  have mw : Measurable w := (ramp_measurable hk.le b).ennreal_ofReal
  have hstep (s : ℝ) (hs : 0 ≤ s) : g₁ s + ∫⁻ y, w (s * A 0 y) ∂μ ≤ w s + g₂ s := by
    rcases hs.eq_or_lt with h0 | hs0
    · simp [g₁, w, low, ramp, ← h0, Real.zero_rpow hk.ne']
    have hsk : 0 < s^κ := Real.rpow_pos_of_pos hs0 _
    have hT := (h.ramp_step b s hs0).1
    simp only [w, hT]
    by_cases h1 : s ≤ 1
    · refine le_trans ?_ le_self_add
      have hy : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs h1)
      have hsp := (h.tilt_split (b := b) hy).2 hb
      have he : -Real.log s + b = b - Real.log s := by ring
      rw [he] at hsp
      have hI : 0 ≤ ∫ y, (A 0 y)^κ * max (b - Real.log s - Real.log (A 0 y)) 0 ∂μ :=
        integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (h.nonneg 0 y) _) (le_max_right _ _)
      simp only [g₁, low, ite_eq_left h1]
      rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_add (mul_nonneg hM hsk.le) (mul_nonneg hsk.le hI)]
      apply ENNReal.ofReal_le_ofReal
      have h2 : ramp κ b s = s^κ * (b - Real.log s) := by
        unfold ramp; rw [max_eq_left (by linarith)]
      rw [h2]
      have h3 := mul_le_mul_of_nonneg_left hsp hsk.le
      change M * s^κ + _ ≤ _
      change _ ≤ s^κ * (b - Real.log s - M) at h3
      nlinarith
    · have h1' : 1 < s := not_le.mp h1
      simp only [g₁, low, ite_eq_right h1, ENNReal.ofReal_zero, mul_zero, zero_add]
      have hg := h.tilt_general (b - Real.log s)
      obtain ⟨c1,c2⟩ := cell_cover hk h1' m
      by_cases h2 : s ≤ Real.exp m
      · have h3 := mul_le_mul_of_nonneg_left hg.1 hsk.le
        calc
          _ ≤ ENNReal.ofReal (ramp κ b s + ν * s^κ) := by
            apply ENNReal.ofReal_le_ofReal
            unfold ramp
            change _ ≤ s^κ * (max (b - Real.log s) 0 + ν) at h3
            linarith
          _ = ENNReal.ofReal (ramp κ b s) + ENNReal.ofReal ν * ENNReal.ofReal (s^κ) := by
            rw [ENNReal.ofReal_add (ramp_nonneg hs) (mul_nonneg hν hsk.le), ENNReal.ofReal_mul hν]
          _ ≤ _ := by
            simp only [g₂]
            gcongr
            exact c1 h2
      · have h2' := not_le.mp h2
        refine le_trans ?_ le_add_self
        have h3 := mul_le_mul_of_nonneg_left hg.2 hsk.le
        have he : s^κ * (Real.exp ((b - Real.log s)*(κ/2)) * ν) =
            ν * (Real.exp (b*(κ/2)) * s^(κ/2)) := by
          have e1 : s^κ = s^(κ/2) * s^(κ/2) := by rw [← Real.rpow_add hs0]; congr 1; ring
          have e2 : Real.exp ((b - Real.log s)*(κ/2)) = Real.exp (b*(κ/2)) * (s^(κ/2))⁻¹ := by
            rw [Real.rpow_def_of_pos hs0, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
          have e3 : s^(κ/2) * (s^(κ/2))⁻¹ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hs0 _).ne'
          rw [e1, e2]
          calc
            _ = ν * (Real.exp (b*(κ/2)) * s^(κ/2)) * (s^(κ/2) * (s^(κ/2))⁻¹) := by ring
            _ = _ := by rw [e3, mul_one]
        calc
          _ ≤ ENNReal.ofReal (ν * (Real.exp (m*(κ/2)) * s^(κ/2))) := by
            apply ENNReal.ofReal_le_ofReal
            refine h3.trans (he.trans_le ?_)
            gcongr
          _ = ENNReal.ofReal ν * ENNReal.ofReal (Real.exp (m*(κ/2)) * s^(κ/2)) := ENNReal.ofReal_mul hν
          _ ≤ _ := by
            simp only [g₂]
            gcongr
            exact c2 h2'
  have hit (N : ℕ) := iterate_error h g₁ g₂ w m₁ mw hstep ht.1.le N
  have hG : (∑' n, ∫⁻ x, g₁ (t * Q A n x) ∂μ) ≤ w t + ∑' n, ∫⁻ x, g₂ (t * Q A n x) ∂μ := by
    apply ENNReal.tsum_le_of_sum_range_le
    intro N
    refine (le_self_add.trans (hit N)).trans ?_
    gcongr
    exact sum_le_tsum _
  have h1 : (∑' n, ∫⁻ x, g₁ (t * Q A n x) ∂μ) = ENNReal.ofReal (M * (t^κ * visits μ A κ t)) := by
    simp only [g₁, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.tsum_mul_left]
    rw [h.low_sum hk1 ht.1, ← ENNReal.ofReal_mul hM]
  have h2 : (∑' n, ∫⁻ x, g₂ (t * Q A n x) ∂μ) ≤
      ENNReal.ofReal (ν * (C * Real.exp (κ/2) * (m+1) * t^κ)) := by
    simp only [g₂, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.tsum_mul_left]
    rw [ENNReal.ofReal_mul hν]
    exact mul_le_mul_right (h.cell_sum hC hH ht.1.le m) _
  have h3 : w t = ENNReal.ofReal (t^κ * (Real.log t⁻¹ + b)) := by
    simp only [w, ramp]
    rw [Real.log_inv] at hL ⊢
    rw [max_eq_left (by linarith)]
    congr 2; ring
  rw [h1, h3] at hG
  have hz : 0 ≤ ν * (C * Real.exp (κ/2) * (m+1) * t^κ) := by positivity
  have hz' : 0 ≤ t^κ * (Real.log t⁻¹ + b) := by positivity
  have h4 := hG.trans (add_le_add le_rfl h2)
  rw [← ENNReal.ofReal_add hz' hz, ENNReal.ofReal_le_ofReal_iff (add_nonneg hz' hz)] at h4
  have h5 : t^κ * (M * visits μ A κ t) ≤
      t^κ * (Real.log t⁻¹ + b + ν * (C * Real.exp (κ/2)) * (m+1)) := by nlinarith
  have h6 := le_of_mul_le_mul_left h5 htk
  have h7 : ν * (C * Real.exp (κ/2)) * (m+1) ≤ (ν * (C * Real.exp (κ/2)) + 1) * (b+2) := by
    have : 0 ≤ ν * (C * Real.exp (κ/2)) := by positivity
    nlinarith
  linarith

/-- Lower bound for the renewal function, for every law. -/
theorem Root.visits_lower (h : Root μ A κ) (hk1 : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ meanCap μ A κ (2 * Real.log t⁻¹) →
      Real.log t⁻¹ ≤ meanCap μ A κ (2 * Real.log t⁻¹) * visits μ A κ t + C := by
  have hk := h.pos
  let r := ∫ x, (A 0 x)^(κ/2) ∂μ
  have hr0 : 0 ≤ r := integral_nonneg fun x => Real.rpow_nonneg (h.nonneg 0 x) _
  have hr1 : r < 1 := h.half.2
  have hr' : 0 < 1 - r := sub_pos.mpr hr1
  refine ⟨(4/κ) * (1-r)⁻¹, by positivity, fun t ht hM => ?_⟩
  let L := Real.log t⁻¹
  have hL : 0 < L := Real.log_pos ((one_lt_inv₀ ht.1).mpr ht.2)
  have hLt : Real.log t = -L := by dsimp only [L]; rw [Real.log_inv, neg_neg]
  let M := meanCap μ A κ (2*L)
  have htk : 0 < t^κ := Real.rpow_pos_of_pos ht.1 _
  let w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (ramp κ 0 s)
  let q : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal ((4/κ) * t^(κ/2)) * ENNReal.ofReal (s^(κ/2))
  let g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal M * ENNReal.ofReal (low κ s) + q s
  have mp : Measurable (fun s : ℝ => ENNReal.ofReal (s^(κ/2))) :=
    (Real.continuous_rpow_const (half_pos hk).le).measurable.ennreal_ofReal
  have mq : Measurable q := mp.const_mul _
  have mg : Measurable g := ((low_measurable hk.le).ennreal_ofReal.const_mul _).add mq
  have mw : Measurable w := (ramp_measurable hk.le 0).ennreal_ofReal
  have hstep (s : ℝ) (hs : 0 ≤ s) : w s ≤ g s + ∫⁻ y, w (s * A 0 y) ∂μ := by
    rcases hs.eq_or_lt with h0 | hs0
    · simp [w, ramp, ← h0, Real.zero_rpow hk.ne']
    have hsk : 0 < s^κ := Real.rpow_pos_of_pos hs0 _
    by_cases h1 : s ≤ 1
    · have hy : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs h1)
      have hT := (h.ramp_step 0 s hs0).1
      have hsp := (h.tilt_split (b := 0) hy).1
      simp only [w, hT, zero_sub]
      rw [hsp]
      have h2 : ramp κ 0 s = s^κ * (-Real.log s) := by unfold ramp; rw [zero_sub, max_eq_left hy]
      rw [h2]
      have hmc : meanCap μ A κ (-Real.log s) ≤ -Real.log s := by
        have hi := integral_mono (h.meanCap_integrable (-Real.log s)) (h.int.const_mul (-Real.log s))
          (fun x => by
            change (A 0 x)^κ * min (Real.log (A 0 x)) (-Real.log s) ≤ -Real.log s * (A 0 x)^κ
            nlinarith [mul_le_mul_of_nonneg_left (min_le_right (Real.log (A 0 x)) (-Real.log s))
              (Real.rpow_nonneg (h.nonneg 0 x) κ)])
        rw [integral_const_mul, h.root, mul_one] at hi
        exact hi
      have hd : 0 ≤ s^κ * (-Real.log s - meanCap μ A κ (-Real.log s)) :=
        mul_nonneg hsk.le (sub_nonneg.mpr hmc)
      have hkey : ENNReal.ofReal (s^κ * meanCap μ A κ (-Real.log s)) ≤ g s := by
        simp only [g, low, ite_eq_left h1]
        by_cases h3 : -Real.log s ≤ 2*L
        · refine le_trans ?_ le_self_add
          rw [← ENNReal.ofReal_mul hM]
          apply ENNReal.ofReal_le_ofReal
          have hmono : meanCap μ A κ (-Real.log s) ≤ M :=
            integral_mono (h.meanCap_integrable _) (h.meanCap_integrable _) (fun x =>
              mul_le_mul_of_nonneg_left (min_le_min_left _ h3) (Real.rpow_nonneg (h.nonneg 0 x) κ))
          nlinarith
        · refine le_trans ?_ le_add_self
          have h3' := not_le.mp h3
          simp only [q]
          rw [← ENNReal.ofReal_mul (by have := Real.rpow_nonneg ht.1.le (κ/2); positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h4 : -Real.log s ≤ (4/κ) * (s^(κ/4))⁻¹ := by
            have := Real.log_le_rpow_div (inv_nonneg.mpr hs) (show 0 < κ/4 by positivity)
            rw [Real.log_inv, Real.inv_rpow hs] at this
            refine this.trans_eq ?_
            field_simp
          have h5 : s^(κ/4) ≤ t^(κ/2) := by
            rw [Real.rpow_def_of_pos hs0, Real.rpow_def_of_pos ht.1, hLt]
            apply Real.exp_le_exp.mpr
            nlinarith
          have e1 : s^κ = s^(κ/2) * s^(κ/4) * s^(κ/4) := by
            rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; congr 1; ring
          have e3 : s^(κ/4) * (s^(κ/4))⁻¹ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hs0 _).ne'
          have hp2 := Real.rpow_nonneg hs (κ/2)
          calc
            _ ≤ s^κ * ((4/κ) * (s^(κ/4))⁻¹) := mul_le_mul_of_nonneg_left (hmc.trans h4) hsk.le
            _ = (4/κ) * s^(κ/4) * s^(κ/2) * (s^(κ/4) * (s^(κ/4))⁻¹) := by rw [e1]; ring
            _ = (4/κ) * s^(κ/4) * s^(κ/2) := by rw [e3, mul_one]
            _ ≤ _ := by gcongr
      calc
        _ = ENNReal.ofReal (s^κ * meanCap μ A κ (-Real.log s) +
            s^κ * (-Real.log s - meanCap μ A κ (-Real.log s))) := by congr 1; ring
        _ ≤ ENNReal.ofReal (s^κ * meanCap μ A κ (-Real.log s)) +
            ENNReal.ofReal (s^κ * (-Real.log s - meanCap μ A κ (-Real.log s))) := ENNReal.ofReal_add_le
        _ ≤ _ := by gcongr
    · have hz : ramp κ 0 s = 0 := by
        unfold ramp
        rw [zero_sub, max_eq_right (by linarith [Real.log_pos (not_le.mp h1)]), mul_zero]
      simp [w, hz]
  have hit (N : ℕ) := iterate_lower h g w mg mw hstep ht.1.le N
  have hp := half_pos hk
  have hpk := half_lt_self hk
  have hpm (N : ℕ) := h.power_moment hp hpk ht.1.le N
  have hrlt : ENNReal.ofReal r < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hr1
  have hrem : Tendsto (fun N => ∫⁻ x, w (t * Q A N x) ∂μ) atTop (𝓝 0) := by
    have hz : Tendsto (fun N : ℕ => ENNReal.ofReal (2/κ) *
        (ENNReal.ofReal (t^(κ/2)) * (ENNReal.ofReal r)^N)) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (t^(κ/2)))
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hrlt) (Or.inr ENNReal.ofReal_ne_top)
      have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2/κ)) h1 (Or.inr ENNReal.ofReal_ne_top)
      simpa using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le) ?_
    intro N
    change (∫⁻ x, w (t * Q A N x) ∂μ) ≤ ENNReal.ofReal (2/κ) *
      (ENNReal.ofReal (t^(κ/2)) * (ENNReal.ofReal (∫ x, (A 0 x)^(κ/2) ∂μ))^N)
    rw [← hpm N, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    simp only [w]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold ramp
    rw [zero_sub]
    exact neg_log_bound hk (mul_nonneg ht.1.le (Q_nonneg A h.nonneg N x))
  have hsum : w t ≤ ∑' n, ∫⁻ x, g (t * Q A n x) ∂μ := by
    have hl := (CompleteLattice.summable (f := fun n => ∫⁻ x, g (t * Q A n x) ∂μ)).hasSum.tendsto_sum_nat.add hrem
    rw [add_zero] at hl
    exact ge_of_tendsto' hl hit
  have mQ (n) : Measurable (fun x => t * Q A n x) := measurable_const.mul (Q_measurable A h.meas n)
  have hgs : (∑' n, ∫⁻ x, g (t * Q A n x) ∂μ) =
      ENNReal.ofReal (M * (t^κ * visits μ A κ t)) + ENNReal.ofReal ((4/κ) * (1-r)⁻¹ * t^κ) := by
    have he (n : ℕ) : (∫⁻ x, g (t * Q A n x) ∂μ) =
        ENNReal.ofReal M * (∫⁻ x, ENNReal.ofReal (low κ (t * Q A n x)) ∂μ) +
        ENNReal.ofReal ((4/κ) * t^(κ/2)) * (ENNReal.ofReal (t^(κ/2)) * (ENNReal.ofReal r)^n) := by
      simp only [g]
      rw [lintegral_add_right _ (show Measurable (fun x => q (t * Q A n x)) from mq.comp (mQ n)),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      simp only [q]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hpm n]
    rw [tsum_congr he, tsum_add, ENNReal.tsum_mul_left, h.low_sum hk1 ht.1, ← ENNReal.ofReal_mul hM]
    congr 1
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    have hgeo : (∑' n : ℕ, (ENNReal.ofReal r)^n) = ENNReal.ofReal (1-r)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hr0 hr1,
        ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hr0 n) (summable_geometric_of_lt_one hr0 hr1)]
      exact tsum_congr fun n => (ENNReal.ofReal_pow hr0 n).symm
    have hp0 := Real.rpow_nonneg ht.1.le (κ/2)
    rw [hgeo, ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e1 : t^κ = t^(κ/2) * t^(κ/2) := by rw [← Real.rpow_add ht.1]; congr 1; ring
    rw [e1]; ring
  have hwt : w t = ENNReal.ofReal (t^κ * L) := by
    simp only [w, ramp]
    rw [zero_sub, hLt, neg_neg, max_eq_left hL.le]
  have hV := h.visits_nonneg t
  rw [hwt, hgs, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum
  have hf : t^κ * L ≤ t^κ * (M * visits μ A κ t + (4/κ) * (1-r)⁻¹) := by nlinarith
  exact le_of_mul_le_mul_left hf htk

end ExcursionRenewalLinear
