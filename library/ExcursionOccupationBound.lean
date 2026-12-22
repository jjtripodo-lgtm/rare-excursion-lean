module

public import ExcursionAffineDistribution

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace ExcursionOccupationBound

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Partial products `A 0 * ... * A (n-1)`. -/
noncomputable def Q (A : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) : ℝ := ∏ i ∈ Finset.range n, A i x

theorem Q_measurable (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (n : ℕ) : Measurable (Q A n) :=
  Finset.measurable_prod _ (fun i _ => hA i)

omit [MeasurableSpace Ω] in
theorem Q_nonneg (A : ℕ → Ω → ℝ) (ha : ∀ i x, 0 ≤ A i x) (n : ℕ) (x : Ω) : 0 ≤ Q A n x :=
  Finset.prod_nonneg (fun i _ => ha i x)

/-- One fresh multiplier. -/
theorem fresh_step (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) (t : ℝ) (n : ℕ) :
    (∫⁻ x, g (t * Q A (n+1) x) ∂μ) = ∫⁻ x, (∫⁻ y, g (t * Q A n x * A 0 y) ∂μ) ∂μ := by
  have hind : IndepFun (Q A n) (A n) μ := by
    have h := hi.indepFun_prod_range_succ hA n
    convert h using 1
    ext x
    simp [Q]
  have hQ := Q_measurable A hA n
  have hprod := IndepFun.map_prod_eq_prod_map_map hQ.aemeasurable (hA n).aemeasurable hind
  have hG : Measurable (fun z : ℝ × ℝ => g (t * z.1 * z.2)) :=
    hg.comp ((measurable_const.mul measurable_fst).mul measurable_snd)
  have : IsProbabilityMeasure (Measure.map (A 0) μ) := by
    constructor
    rw [Measure.map_apply (hA 0) MeasurableSet.univ, preimage_univ, measure_univ]
  calc
    _ = ∫⁻ x, (fun z : ℝ × ℝ => g (t * z.1 * z.2)) (Q A n x, A n x) ∂μ := by
      refine lintegral_congr fun x => ?_
      simp only [Q, Finset.prod_range_succ, mul_assoc]
    _ = ∫⁻ z, g (t * z.1 * z.2) ∂(Measure.map (fun x => (Q A n x, A n x)) μ) :=
      (lintegral_map hG (hQ.prodMk (hA n))).symm
    _ = ∫⁻ q, (∫⁻ a, g (t * q * a) ∂(Measure.map (A 0) μ)) ∂(Measure.map (Q A n) μ) := by
      rw [hprod, hd n, lintegral_prod _ hG.aemeasurable]
    _ = ∫⁻ x, (∫⁻ a, g (t * Q A n x * a) ∂(Measure.map (A 0) μ)) ∂μ :=
      lintegral_map hG.lintegral_prod_right' hQ
    _ = _ := by
      refine lintegral_congr fun x => ?_
      exact lintegral_map (hg.comp (measurable_const.mul measurable_id)) (hA 0)

/-- Exact finite iteration of a one-step identity. -/
theorem iterate_identity (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (D Φ : ℝ → ℝ≥0∞) (hD : Measurable D) (hΦ : Measurable Φ)
    (h : ∀ s, 0 ≤ s → Φ s = D s + ∫⁻ y, Φ (s * A 0 y) ∂μ) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    Φ t = (∑ n ∈ Finset.range N, ∫⁻ x, D (t * Q A n x) ∂μ) + ∫⁻ x, Φ (t * Q A N x) ∂μ := by
  induction N with
  | zero => simp [Q]
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, add_assoc, fresh_step μ A hA hi hd Φ hΦ t N,
      ← lintegral_add_left (show Measurable (fun x => D (t * Q A N x)) from
        hD.comp (measurable_const.mul (Q_measurable A hA N)))]
    congr 1
    exact lintegral_congr fun x => h _ (mul_nonneg ht (Q_nonneg A ha N x))

/-- Iteration of a one-step inequality. -/
theorem iterate_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (g w : ℝ → ℝ≥0∞) (hg : Measurable g) (hw : Measurable w)
    (h : ∀ s, 0 ≤ s → g s + ∫⁻ y, w (s * A 0 y) ∂μ ≤ w s) {t : ℝ} (ht : 0 ≤ t) :
    (∑' n, ∫⁻ x, g (t * Q A n x) ∂μ) ≤ w t := by
  have key (N : ℕ) :
      (∑ n ∈ Finset.range N, ∫⁻ x, g (t * Q A n x) ∂μ) + ∫⁻ x, w (t * Q A N x) ∂μ ≤ w t := by
    induction N with
    | zero => simp [Q]
    | succ N ih =>
      refine le_trans ?_ ih
      rw [Finset.sum_range_succ, add_assoc, fresh_step μ A hA hi hd w hw t N,
        ← lintegral_add_left (show Measurable (fun x => g (t * Q A N x)) from
          hg.comp (measurable_const.mul (Q_measurable A hA N)))]
      gcongr with x
      exact h _ (mul_nonneg ht (Q_nonneg A ha N x))
  exact ENNReal.tsum_le_of_sum_range_le fun N => le_self_add.trans (key N)

/-- The comparison function `min (s^κ) (s^p)`. -/
theorem comparison_step (μ : Measure Ω) [IsProbabilityMeasure μ] (a : Ω → ℝ)
    (hn : ∀ x, 0 ≤ a x) {κ p : ℝ} (hp : 0 < p) (hpk : p < κ)
    (hki : Integrable (fun x => (a x)^κ) μ) (hroot : (∫ x, (a x)^κ ∂μ) = 1)
    (hpi : Integrable (fun x => (a x)^p) μ) (hpm : (∫ x, (a x)^p ∂μ) < 1) {s : ℝ} (hs : 0 ≤ s) :
    (if 1 < s then ENNReal.ofReal (1 - ∫ x, (a x)^p ∂μ) else 0) +
      (∫⁻ y, ENNReal.ofReal (min ((s * a y)^κ) ((s * a y)^p)) ∂μ) ≤
      ENNReal.ofReal (min (s^κ) (s^p)) := by
  have hκ := hp.trans hpk
  have pow_int {q : ℝ} (hq : 0 < q) (hqi : Integrable (fun x => (a x)^q) μ) :
      (∫⁻ y, ENNReal.ofReal ((s * a y)^q) ∂μ) = ENNReal.ofReal (s^q * ∫ x, (a x)^q ∂μ) := by
    simp only [Real.mul_rpow hs (hn _)]
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hqi.const_mul _)
      (ae_of_all _ fun x => mul_nonneg (Real.rpow_nonneg hs _) (Real.rpow_nonneg (hn x) _))]
  split_ifs with h1
  · have hle : (∫⁻ y, ENNReal.ofReal (min ((s * a y)^κ) ((s * a y)^p)) ∂μ) ≤
        ENNReal.ofReal (s^p * ∫ x, (a x)^p ∂μ) := by
      rw [← pow_int hp hpi]
      exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (min_le_right _ _)
    have hsp : 1 ≤ s^p := Real.one_le_rpow h1.le hp.le
    have hmn : 0 ≤ ∫ x, (a x)^p ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hn x) _
    rw [min_eq_right (Real.rpow_le_rpow_of_exponent_le h1.le hpk.le)]
    refine (add_le_add le_rfl hle).trans ?_
    rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  · have hs1 : s ≤ 1 := not_lt.mp h1
    have hle : (∫⁻ y, ENNReal.ofReal (min ((s * a y)^κ) ((s * a y)^p)) ∂μ) ≤
        ENNReal.ofReal (s^κ * ∫ x, (a x)^κ ∂μ) := by
      rw [← pow_int hκ hki]
      exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    rw [zero_add]
    refine hle.trans ?_
    rw [hroot, mul_one]
    apply ENNReal.ofReal_le_ofReal
    refine le_min le_rfl ?_
    rcases hs.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hκ.ne', Real.zero_rpow hp.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge h0 hs1 hpk.le

/-- Expected number of visits of `t * Q n` above one. No renewal theorem and no
nonarithmetic assumption is used. -/
theorem expected_visits (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))) {κ : ℝ} (hk : 0 < κ)
    (hki : Integrable (fun x => (A 0 x)^κ) μ) (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      (∑' n, μ {x | 1 < t * Q A n x}) ≤ ENNReal.ofReal (C * t^κ) := by
  have hp : 0 < κ/2 := half_pos hk
  have hpk : κ/2 < κ := half_lt_self hk
  obtain ⟨hpi,hpm⟩ := ExcursionStrictMoment.subroot (A 0) (hA 0) (ha 0) hnot hp hpk hki hroot
  let c := 1 - ∫ x, (A 0 x)^(κ/2) ∂μ
  have hc : 0 < c := sub_pos.mpr hpm
  refine ⟨c⁻¹, inv_pos.mpr hc, fun t ht => ?_⟩
  let g : ℝ → ℝ≥0∞ := fun s => if 1 < s then ENNReal.ofReal c else 0
  let w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (min (s^κ) (s^(κ/2)))
  have hg : Measurable g := Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have hw : Measurable w := by
    apply Measurable.ennreal_ofReal
    exact (Real.continuous_rpow_const hk.le).measurable.min (Real.continuous_rpow_const hp.le).measurable
  have h := iterate_bound μ A hA ha hi hd g w hg hw
    (fun s hs => comparison_step μ (A 0) (ha 0) hp hpk hki hroot hpi hpm hs) ht
  have he (n : ℕ) : (∫⁻ x, g (t * Q A n x) ∂μ) = ENNReal.ofReal c * μ {x | 1 < t * Q A n x} := by
    have hS : MeasurableSet {x | 1 < t * Q A n x} :=
      measurableSet_lt measurable_const (measurable_const.mul (Q_measurable A hA n))
    rw [← lintegral_indicator_const hS]
    refine lintegral_congr fun x => ?_
    simp only [g, indicator, mem_ofPred_eq]
  simp only [he, ENNReal.tsum_mul_left] at h
  have hc0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), ENNReal.ofReal_inv_of_pos hc]
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))

theorem dyadic_cover {q s : ℝ} (hq : 0 < q) (hs : 0 ≤ s) :
    ENNReal.ofReal ((min s 1)^q) ≤
      ∑' j : ℕ, ENNReal.ofReal ((2:ℝ)^q * ((2:ℝ)^(-q))^j) * (if 1 < (2:ℝ)^j * s then 1 else 0) := by
  rcases hs.eq_or_lt with h0 | h0
  · simp [← h0, Real.zero_rpow hq.ne']
  by_cases h1 : 1 < s
  · refine le_trans ?_ (le_tsum _ 0)
    simp only [pow_zero, one_mul, mul_one, ite_eq_left h1, min_eq_right h1.le, Real.one_rpow]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by norm_num) hq.le)
  · have hs1 : s ≤ 1 := not_lt.mp h1
    have hex : ∃ j : ℕ, 1 < (2:ℝ)^j * s := by
      obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/s) (by norm_num : (1:ℝ) < 2)
      exact ⟨j, (div_lt_iff₀ h0).mp hj⟩
    classical
    let j := Nat.find hex
    have hj : 1 < (2:ℝ)^j * s := Nat.find_spec hex
    have hj0 : j ≠ 0 := by
      intro hz
      rw [hz, pow_zero, one_mul] at hj
      exact h1 hj
    obtain ⟨i,hiEq⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hprev : (2:ℝ)^i * s ≤ 1 := not_lt.mp (Nat.find_min hex (show i < j by omega))
    refine le_trans ?_ (le_tsum _ j)
    rw [ite_eq_left hj, mul_one, min_eq_left hs1]
    apply ENNReal.ofReal_le_ofReal
    have hle : s ≤ 2 * ((2:ℝ)^j)⁻¹ := by
      rw [hiEq, pow_succ, mul_inv, ← div_eq_mul_inv, mul_div_assoc']
      rw [show 2 * ((2:ℝ)^i)⁻¹ / 2 = ((2:ℝ)^i)⁻¹ by ring]
      rwa [← one_div, le_div_iff₀ (by positivity), mul_comm]
    calc
      s^q ≤ (2 * ((2:ℝ)^j)⁻¹)^q := Real.rpow_le_rpow hs hle hq.le
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by positivity),
          Real.rpow_neg (by norm_num), inv_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (j:ℝ) q]

/-- Occupation bound: capped powers above the critical one sum to the critical order. -/
theorem occupation_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))) {κ q : ℝ} (hk : 0 < κ) (hkq : κ < q)
    (hki : Integrable (fun x => (A 0 x)^κ) μ) (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      (∑' n, ∫⁻ x, ENNReal.ofReal ((min (t * Q A n x) 1)^q) ∂μ) ≤ ENNReal.ofReal (C * t^κ) := by
  obtain ⟨C,hC,hv⟩ := expected_visits μ A hA ha hi hd hnot hk hki hroot
  have hq := hk.trans hkq
  let r : ℝ := (2:ℝ)^(κ-q)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let c : ℕ → ℝ := fun j => (2:ℝ)^q * ((2:ℝ)^(-q))^j
  have hc (j) : 0 < c j := by positivity
  refine ⟨(2:ℝ)^q * C * (1-r)⁻¹, by have := sub_pos.mpr hr1; positivity, fun t ht => ?_⟩
  have mQ (n) := Q_measurable A hA n
  have hS (n j : ℕ) : MeasurableSet {x | 1 < (2:ℝ)^j * (t * Q A n x)} :=
    measurableSet_lt measurable_const (measurable_const.mul (measurable_const.mul (mQ n)))
  have h1 (n : ℕ) : (∫⁻ x, ENNReal.ofReal ((min (t * Q A n x) 1)^q) ∂μ) ≤
      ∑' j : ℕ, ENNReal.ofReal (c j) * μ {x | 1 < (2:ℝ)^j * (t * Q A n x)} := by
    calc
      _ ≤ ∫⁻ x, ∑' j : ℕ, ENNReal.ofReal (c j) *
          (if 1 < (2:ℝ)^j * (t * Q A n x) then 1 else 0) ∂μ :=
        lintegral_mono fun x => dyadic_cover hq (mul_nonneg ht (Q_nonneg A ha n x))
      _ = _ := by
        rw [lintegral_tsum (fun j => ((measurable_const.ite (hS n j) measurable_const).const_mul _).aemeasurable)]
        refine tsum_congr fun j => ?_
        rw [lintegral_const_mul _ (measurable_const.ite (hS n j) measurable_const)]
        congr 1
        rw [← lintegral_indicator_one (hS n j)]
        rfl
  calc
    _ ≤ ∑' n, ∑' j : ℕ, ENNReal.ofReal (c j) * μ {x | 1 < (2:ℝ)^j * (t * Q A n x)} :=
      tsum_le_tsum h1
    _ = ∑' j : ℕ, ENNReal.ofReal (c j) * ∑' n, μ {x | 1 < ((2:ℝ)^j * t) * Q A n x} := by
      rw [tsum_comm]
      refine tsum_congr fun j => ?_
      rw [ENNReal.tsum_mul_left]
      simp only [mul_assoc]
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((2:ℝ)^q * C * t^κ * r^j) := by
      refine tsum_le_tsum fun j => ?_
      refine (mul_le_mul_right (hv ((2:ℝ)^j * t) (by positivity)) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (hc j).le]
      congr 1
      have hrj : r^j = ((2:ℝ)^(-q))^j * ((2:ℝ)^j)^κ := by
        dsimp only [r]
        simp only [← Real.rpow_natCast]
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring
      rw [Real.mul_rpow (by positivity) ht, hrj]
      ring
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left _), tsum_mul_left,
        tsum_geometric_of_lt_one hr0.le hr1]
      congr 1; ring

end ExcursionOccupationBound
