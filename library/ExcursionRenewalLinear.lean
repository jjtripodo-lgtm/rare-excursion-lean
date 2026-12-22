module

public import ExcursionOccupationBound
public import ExcursionManuscriptCoupling
public import ExcursionNonlinearCap

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace ExcursionRenewalLinear
open ExcursionOccupationBound ExcursionPerpetuityAtRoot

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Capped power, as an extended nonnegative real. -/
noncomputable def cap (q y : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((min y 1)^q)

/-- The truncated moment of the scaled perpetuity. -/
noncomputable def Phi (μ : Measure Ω) (A : ℕ → Ω → ℝ) (q s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, cap q (s * perpetuity A x) ∂μ

/-- The forcing term of the renewal equation. -/
noncomputable def D (μ : Measure Ω) (A : ℕ → Ω → ℝ) (q s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((min (s * perpetuity A x) 1)^q - (min (s * (perpetuity A x - 1)) 1)^q) ∂μ

theorem cap_measurable {q : ℝ} (hq : 0 ≤ q) : Measurable (cap q) :=
  ((Real.continuous_rpow_const hq).measurable.comp (measurable_id.min measurable_const)).ennreal_ofReal

theorem perpetuity_measurable (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) :
    Measurable (perpetuity A) :=
  ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval hA)

theorem Phi_measurable (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) {q : ℝ} (hq : 0 ≤ q) : Measurable (Phi μ A q) := by
  have h : Measurable (fun z : ℝ × Ω => cap q (z.1 * perpetuity A z.2)) :=
    (cap_measurable hq).comp (measurable_fst.mul ((perpetuity_measurable A hA).comp measurable_snd))
  exact h.lintegral_prod_right'

theorem D_measurable (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) {q : ℝ} (hq : 0 ≤ q) : Measurable (D μ A q) := by
  have hr := (Real.continuous_rpow_const hq).measurable
  have hW : Measurable (fun z : ℝ × Ω => perpetuity A z.2) :=
    (perpetuity_measurable A hA).comp measurable_snd
  have h : Measurable (fun z : ℝ × Ω => ENNReal.ofReal
      ((min (z.1 * perpetuity A z.2) 1)^q - (min (z.1 * (perpetuity A z.2 - 1)) 1)^q)) := by
    apply Measurable.ennreal_ofReal
    exact (hr.comp ((measurable_fst.mul hW).min measurable_const)).sub
      (hr.comp ((measurable_fst.mul (hW.sub measurable_const)).min measurable_const))
  exact h.lintegral_prod_right'

/-- Hypotheses shared by the results: an iid nonnegative sequence with a positive moment root. -/
structure Root (μ : Measure Ω) (A : ℕ → Ω → ℝ) (κ : ℝ) : Prop where
  meas : ∀ i, Measurable (A i)
  nonneg : ∀ i x, 0 ≤ A i x
  indep : iIndepFun A μ
  same : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ
  nontrivial : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))
  pos : 0 < κ
  int : Integrable (fun x => (A 0 x)^κ) μ
  root : (∫ x, (A 0 x)^κ ∂μ) = 1

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Ω → ℝ} {κ : ℝ}

theorem Root.one_le (h : Root μ A κ) : ∀ᵐ x ∂μ, 1 ≤ perpetuity A x := by
  filter_upwards [ExcursionAffine.ae_affine_identity A h.meas h.nonneg h.indep h.same h.nontrivial
    h.pos h.int h.root] with x hx
  rw [hx]
  have : 0 ≤ A 0 x * perpetuity (fun i => A (i+1)) x :=
    mul_nonneg (h.nonneg 0 x) (tsum_nonneg (fun _ => Finset.prod_nonneg (fun j _ => h.nonneg (j+1) x)))
  linarith

theorem Root.moment (h : Root μ A κ) {p : ℝ} (hp : 0 < p) (hpk : p < κ) :
    Integrable (fun x => (perpetuity A x)^p) μ :=
  perpetuity_integrable_rpow A h.meas h.nonneg h.indep h.same h.nontrivial hp hpk h.int h.root

theorem capped_mono {q a b : ℝ} (hq : 0 ≤ q) (hb : 0 ≤ b) (hba : b ≤ a) :
    (min b 1)^q ≤ (min a 1)^q :=
  Real.rpow_le_rpow (le_min hb zero_le_one) (min_le_min_right _ hba) hq

/-- The exact renewal equation. -/
theorem Root.equation (h : Root μ A κ) {q : ℝ} (hq : 0 ≤ q) {s : ℝ} (hs : 0 ≤ s) :
    Phi μ A q s = D μ A q s + ∫⁻ x, cap q (s * (perpetuity A x - 1)) ∂μ ∧
    (∫⁻ x, cap q (s * (perpetuity A x - 1)) ∂μ) = ∫⁻ y, Phi μ A q (s * A 0 y) ∂μ := by
  have hW := perpetuity_measurable A h.meas
  constructor
  · have hm : Measurable (fun x => cap q (s * (perpetuity A x - 1))) :=
      (cap_measurable hq).comp (measurable_const.mul (hW.sub measurable_const))
    unfold Phi D
    rw [← lintegral_add_right _ hm]
    apply lintegral_congr_ae
    filter_upwards [h.one_le] with x hx
    have hb : 0 ≤ s * (perpetuity A x - 1) := mul_nonneg hs (by linarith)
    have hle : s * (perpetuity A x - 1) ≤ s * perpetuity A x := mul_le_mul_of_nonneg_left (by linarith) hs
    unfold cap
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (capped_mono hq hb hle))
      (Real.rpow_nonneg (le_min hb zero_le_one) _), sub_add_cancel]
  · have hd := ExcursionAffine.affine_distribution A h.meas h.nonneg h.indep h.same h.nontrivial
      h.pos h.int h.root
    have hc : Measurable (fun u : ℝ => cap q (s * (u - 1))) :=
      (cap_measurable hq).comp (measurable_const.mul (measurable_id.sub measurable_const))
    have hz : Measurable (fun z : ℝ × ℝ => 1 + z.1 * z.2) :=
      measurable_const.add (measurable_fst.mul measurable_snd)
    have : IsProbabilityMeasure (Measure.map (perpetuity A) μ) := by
      constructor
      rw [Measure.map_apply hW MeasurableSet.univ, preimage_univ, measure_univ]
    have hG : Measurable (fun z : ℝ × ℝ => cap q (s * (1 + z.1 * z.2 - 1))) := hc.comp hz
    calc
      _ = ∫⁻ u, cap q (s * (u - 1)) ∂(Measure.map (perpetuity A) μ) := (lintegral_map hc hW).symm
      _ = ∫⁻ z, cap q (s * (1 + z.1 * z.2 - 1))
            ∂((Measure.map (A 0) μ).prod (Measure.map (perpetuity A) μ)) := by
        conv_lhs => rw [hd]
        exact lintegral_map hc hz
      _ = ∫⁻ a, (∫⁻ u, cap q (s * (1 + a * u - 1)) ∂(Measure.map (perpetuity A) μ))
            ∂(Measure.map (A 0) μ) := lintegral_prod _ hG.aemeasurable
      _ = ∫⁻ y, (∫⁻ u, cap q (s * (1 + A 0 y * u - 1)) ∂(Measure.map (perpetuity A) μ)) ∂μ :=
        lintegral_map hG.lintegral_prod_right' (h.meas 0)
      _ = _ := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_map (show Measurable (fun u : ℝ => cap q (s * (1 + A 0 y * u - 1))) from
          (cap_measurable hq).comp (measurable_const.mul
            ((measurable_const.add (measurable_const.mul measurable_id)).sub measurable_const))) hW]
        unfold Phi
        refine lintegral_congr fun x => ?_
        simp only [add_sub_cancel_left, mul_assoc]

theorem Root.power_moment (h : Root μ A κ) {p : ℝ} (hp : 0 < p) (hpk : p < κ) {t : ℝ}
    (ht : 0 ≤ t) (N : ℕ) :
    (∫⁻ x, ENNReal.ofReal ((t * Q A N x)^p) ∂μ) =
      ENNReal.ofReal (t^p) * (ENNReal.ofReal (∫ x, (A 0 x)^p ∂μ))^N := by
  have hpi := (ExcursionStrictMoment.subroot (A 0) (h.meas 0) (h.nonneg 0) h.nontrivial hp hpk
    h.int h.root).1
  have hg : Measurable (fun s : ℝ => ENNReal.ofReal (s^p)) :=
    (Real.continuous_rpow_const hp.le).measurable.ennreal_ofReal
  induction N with
  | zero => simp [Q]
  | succ N ih =>
    rw [fresh_step μ A h.meas h.indep h.same _ hg t N, pow_succ, ← mul_assoc, ← ih,
      ← lintegral_mul_const _ (show Measurable (fun x => ENNReal.ofReal ((t * Q A N x)^p)) from
        hg.comp (measurable_const.mul (Q_measurable A h.meas N)))]
    refine lintegral_congr fun x => ?_
    have hx := mul_nonneg ht (Q_nonneg A h.nonneg N x)
    simp only [Real.mul_rpow hx (h.nonneg 0 _)]
    change _ = ENNReal.ofReal ((t * Q A N x)^p) * _
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx _), ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hpi.const_mul _)
      (ae_of_all _ fun y => mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg (h.nonneg 0 y) _))]

theorem cap_le_rpow {p q y : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hy : 0 ≤ y) : (min y 1)^q ≤ y^p := by
  rcases hy.eq_or_lt with h0 | h0
  · rw [← h0, min_eq_left zero_le_one, Real.zero_rpow (hp.trans_le hpq).ne', Real.zero_rpow hp.ne']
  · exact (Real.rpow_le_rpow_of_exponent_ge (lt_min h0 one_pos) (min_le_right _ _) hpq).trans
      (Real.rpow_le_rpow (le_min hy zero_le_one) (min_le_left _ _) hp.le)

/-- The truncated moment is an exact series of forcing terms. -/
theorem Root.series (h : Root μ A κ) {q : ℝ} (hkq : κ ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    Phi μ A q t = ∑' n, ∫⁻ x, D μ A q (t * Q A n x) ∂μ := by
  have hq : 0 ≤ q := h.pos.le.trans hkq
  have hp : 0 < κ/2 := half_pos h.pos
  have hpk : κ/2 < κ := half_lt_self h.pos
  let m := ∫ x, (A 0 x)^(κ/2) ∂μ
  have hm := (ExcursionStrictMoment.subroot (A 0) (h.meas 0) (h.nonneg 0) h.nontrivial hp hpk
    h.int h.root).2
  let c := ∫⁻ x, ENNReal.ofReal ((perpetuity A x)^(κ/2)) ∂μ
  have hc : c ≠ ⊤ := (h.moment hp hpk).lintegral_lt_top.ne
  have hb (s : ℝ) (hs : 0 ≤ s) : Phi μ A q s ≤ ENNReal.ofReal (s^(κ/2)) * c := by
    unfold Phi c
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [h.one_le] with x hx
    have hx0 : 0 ≤ perpetuity A x := by linarith
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs _), ← Real.mul_rpow hs hx0]
    exact ENNReal.ofReal_le_ofReal (cap_le_rpow hp (hpk.le.trans hkq) (mul_nonneg hs hx0))
  have hrem : Tendsto (fun N => ∫⁻ x, Phi μ A q (t * Q A N x) ∂μ) atTop (𝓝 0) := by
    have hm' : ENNReal.ofReal m < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hm
    have hz : Tendsto (fun N : ℕ => (ENNReal.ofReal (t^(κ/2)) * (ENNReal.ofReal m)^N) * c) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (t^(κ/2)))
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hm') (Or.inr ENNReal.ofReal_ne_top)
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hc)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le) ?_
    intro N
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal ((t * Q A N x)^(κ/2)) * c ∂μ :=
        lintegral_mono fun x => hb _ (mul_nonneg ht (Q_nonneg A h.nonneg N x))
      _ = _ := by rw [lintegral_mul_const' _ _ hc, h.power_moment hp hpk ht N]
  have hid (N : ℕ) := iterate_identity μ A h.meas h.nonneg h.indep h.same (D μ A q) (Phi μ A q)
    (D_measurable μ A h.meas hq) (Phi_measurable μ A h.meas hq)
    (fun s hs => (h.equation hq hs).1.trans (by rw [(h.equation hq hs).2])) ht N
  have hs := CompleteLattice.summable (f := fun n => ∫⁻ x, D μ A q (t * Q A n x) ∂μ) |>.hasSum.tendsto_sum_nat
  have hlim := hs.add hrem
  rw [add_zero] at hlim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr (fun N => hid N)) hlim

theorem rpow_sub_le {q x y : ℝ} (hq : 1 ≤ q) (hy : 0 ≤ y) (hyx : y ≤ x) :
    x^q - y^q ≤ q * x^(q-1) * (x-y) := by
  rcases (hy.trans hyx).eq_or_lt with h0 | h0
  · have : y = 0 := le_antisymm (h0 ▸ hyx) hy
    simp [← h0, this]
  · have hb := one_add_mul_self_le_rpow_one_add (s := y/x-1)
      (by have := div_nonneg hy h0.le; linarith) hq
    rw [add_sub_cancel, Real.div_rpow hy h0.le] at hb
    have hxq : 0 < x^q := Real.rpow_pos_of_pos h0 _
    have h1 := mul_le_mul_of_nonneg_left hb hxq.le
    rw [mul_div_cancel₀ _ hxq.ne'] at h1
    have h2 : x^q = x^(q-1) * x := by
      rw [← Real.rpow_add_one h0.ne', sub_add_cancel]
    have h3 : x^q * (1 + q*(y/x-1)) = x^q - q*x^(q-1)*(x-y) := by
      rw [h2]; field_simp; ring
    linarith

/-- Power tail for every law: no nonarithmetic hypothesis. -/
theorem Root.tail (h : Root μ A κ) (hk1 : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → μ {x | 1 < t * perpetuity A x} ≤ ENNReal.ofReal (C * t^κ) := by
  let p := κ - 1/2
  let q := κ + 1/2
  have hp : 0 < p := by dsimp [p]; linarith
  have hpk : p < κ := by dsimp [p]; linarith
  have hkq : κ < q := by dsimp [q]; linarith
  have hq1 : 1 ≤ q := by dsimp [q]; linarith
  have hqp : q - 1 = p := by dsimp [q,p]; ring
  let M := ∫ x, (perpetuity A x)^p ∂μ
  have hM : 0 ≤ M := by
    apply integral_nonneg_of_ae
    filter_upwards [h.one_le] with x hx
    exact Real.rpow_nonneg (by linarith) _
  let C0 := q*M+1
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  have hD (s : ℝ) (hs : 0 ≤ s) : D μ A q s ≤ ENNReal.ofReal C0 * cap q s := by
    by_cases h1 : 1 < s
    · have hD1 : D μ A q s ≤ 1 := by
        calc
          _ ≤ ∫⁻ _, (1:ℝ≥0∞) ∂μ := by
            apply lintegral_mono_ae
            filter_upwards [h.one_le] with x hx
            rw [← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            have h2 : 0 ≤ (min (s * (perpetuity A x - 1)) 1)^q :=
              Real.rpow_nonneg (le_min (mul_nonneg hs (by linarith)) zero_le_one) _
            have h3 : (min (s * perpetuity A x) 1)^q ≤ 1 :=
              Real.rpow_le_one (le_min (mul_nonneg hs (by linarith)) zero_le_one) (min_le_right _ _)
                (by linarith)
            linarith
          _ = 1 := by simp
      refine hD1.trans ?_
      unfold cap
      rw [min_eq_right h1.le, Real.one_rpow, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by dsimp [C0]; nlinarith)
    · have hs1 : s ≤ 1 := not_lt.mp h1
      have hint := ((h.moment hp hpk).const_mul (q * s^q))
      calc
        _ ≤ ∫⁻ x, ENNReal.ofReal ((q * s^q) * (perpetuity A x)^p) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [h.one_le] with x hx
          apply ENNReal.ofReal_le_ofReal
          have hx0 : 0 ≤ perpetuity A x := by linarith
          have ha : 0 ≤ s * perpetuity A x := mul_nonneg hs hx0
          have hb : 0 ≤ s * (perpetuity A x - 1) := mul_nonneg hs (by linarith)
          have hba : s * (perpetuity A x - 1) ≤ s * perpetuity A x := by nlinarith
          have h2 := rpow_sub_le hq1 (le_min hb zero_le_one) (min_le_min_right 1 hba)
          have h3 := (ExcursionNonlinearCap.clip_sub hba).2
          unfold ExcursionNonlinearCap.clip at h3
          have h4 : s * perpetuity A x - s * (perpetuity A x - 1) = s := by ring
          rw [h4] at h3
          rw [hqp] at h2
          have h5 : (min (s * perpetuity A x) 1)^p ≤ s^p * (perpetuity A x)^p := by
            rw [← Real.mul_rpow hs hx0]
            exact Real.rpow_le_rpow (le_min ha zero_le_one) (min_le_left _ _) hp.le
          refine h2.trans ?_
          have h6 : s^q = s^p * s := by
            rcases hs.eq_or_lt with h0 | h0
            · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
            · rw [← Real.rpow_add_one h0.ne', ← hqp, sub_add_cancel]
          rw [h6]
          have h7 : 0 ≤ (min (s * perpetuity A x) 1)^p := Real.rpow_nonneg (le_min ha zero_le_one) _
          calc
            _ ≤ q * (min (s * perpetuity A x) 1)^p * s :=
              mul_le_mul_of_nonneg_left h3 (mul_nonneg (by linarith) h7)
            _ ≤ q * (s^p * (perpetuity A x)^p) * s := by gcongr
            _ = _ := by ring
        _ = ENNReal.ofReal ((q * s^q) * M) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint, integral_const_mul]
          filter_upwards [h.one_le] with x hx
          have : 0 ≤ (perpetuity A x)^p := Real.rpow_nonneg (by linarith) _
          have := Real.rpow_nonneg hs q
          change 0 ≤ _
          positivity
        _ ≤ _ := by
          unfold cap
          rw [min_eq_left hs1, ← ENNReal.ofReal_mul hC0.le]
          apply ENNReal.ofReal_le_ofReal
          have := Real.rpow_nonneg hs q
          dsimp [C0]
          nlinarith
  obtain ⟨C,hC,hocc⟩ := occupation_bound μ A h.meas h.nonneg h.indep h.same h.nontrivial
    h.pos hkq h.int h.root
  refine ⟨C0*C, mul_pos hC0 hC, fun t ht => ?_⟩
  have hS : MeasurableSet {x | 1 < t * perpetuity A x} :=
    measurableSet_lt measurable_const (measurable_const.mul (perpetuity_measurable A h.meas))
  calc
    _ = ∫⁻ x, indicator {x | 1 < t * perpetuity A x} 1 x ∂μ := (lintegral_indicator_one hS).symm
    _ ≤ Phi μ A q t := by
      refine lintegral_mono fun x => ?_
      by_cases hx : 1 < t * perpetuity A x
      · rw [indicator_of_mem (show x ∈ {x | 1 < t * perpetuity A x} from hx)]
        simp [cap, min_eq_right hx.le]
      · rw [indicator_of_notMem (show x ∉ {x | 1 < t * perpetuity A x} from hx)]
        exact zero_le
    _ = ∑' n, ∫⁻ x, D μ A q (t * Q A n x) ∂μ := h.series hkq.le ht
    _ ≤ ∑' n, ENNReal.ofReal C0 * ∫⁻ x, cap q (t * Q A n x) ∂μ := by
      refine tsum_le_tsum fun n => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun x => hD _ (mul_nonneg ht (Q_nonneg A h.nonneg n x))
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, mul_assoc, ENNReal.ofReal_mul hC0.le]
      exact mul_le_mul_right (hocc t ht) _

end ExcursionRenewalLinear
