module

public import ExcursionPerpetuityAtRoot
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ExcursionSmallLp
theorem rpow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hn : ∀ i, 0 ≤ f i) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i)^p ≤ ∑ i ∈ s, (f i)^p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp.ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (hn i) (Finset.sum_nonneg fun j _ => hn j) hp.le hp1).trans
      (add_le_add_right ih _)

theorem integrable_small_rpow_tsum_geometric {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Q : ℕ → Ω → ℝ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hQ : ∀ n, Measurable (Q n)) (hn : ∀ n x, 0 ≤ Q n x)
    (r : ℝ≥0∞) (hr : r < 1)
    (hM : ∀ n, (∫⁻ x, ENNReal.ofReal ((Q n x)^p) ∂μ) ≤ r^n) :
    Integrable (fun x => (∑' n, Q n x)^p) μ := by
  let F : ℕ → Ω → ℝ≥0∞ := fun n x => ENNReal.ofReal ((Q n x)^p)
  have hFm : ∀ n, Measurable (F n) := fun n =>
    ((Real.continuous_rpow_const hp.le).measurable.comp (hQ n)).ennreal_ofReal
  have hM' : (∑' n, ∫⁻ x, F n x ∂μ) ≠ ⊤ := by
    refine (lt_of_le_of_lt (tsum_le_tsum hM) ?_).ne
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr)
  have htop : ∫⁻ x, ∑' n, F n x ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (hFm n).aemeasurable)]
    exact hM'
  have hfin : ∀ᵐ x ∂μ, (∑' n, F n x) < ⊤ := ae_lt_top (Measurable.tsum hFm) htop
  apply (integrable_toReal_of_lintegral_ne_top (Measurable.tsum hFm).aemeasurable htop).mono'
  · exact ((Real.continuous_rpow_const hp.le).measurable.comp (Measurable.tsum hQ)).aestronglyMeasurable
  · filter_upwards [hfin, ExcursionPrefixAE.prefix_exists_of_fractional_moments μ Q p hp.le hp1 hQ hn hM'] with x hfin hs
    have hps : Summable (fun n => (Q n x)^p) := by
      convert ENNReal.summable_toReal hfin.ne using 1
      ext n
      exact (ENNReal.toReal_ofReal (Real.rpow_nonneg (hn n x) _)).symm
    have he : (∑' n, F n x).toReal = ∑' n, (Q n x)^p := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => Real.rpow_nonneg (hn n x) _) hps]
      exact ENNReal.toReal_ofReal (tsum_nonneg fun n => Real.rpow_nonneg (hn n x) _)
    rw [he, Real.norm_of_nonneg (Real.rpow_nonneg (tsum_nonneg (fun n => hn n x)) _)]
    apply le_of_tendsto_of_tendsto ((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp
      hs.hasSum.tendsto_sum_nat) hps.hasSum.tendsto_sum_nat
    exact Eventually.of_forall (fun n => rpow_sum_le (Finset.range n) (fun n => Q n x) (fun n => hn n x) p hp hp1)


end ExcursionSmallLp

namespace ExcursionLp
theorem memLp_tsum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (q : ℝ≥0∞) (hq : 1 ≤ q) (Q : ℕ → Ω → ℝ)
    (hs : (∑' n, eLpNorm (Q n) q μ) ≠ ⊤) :
    MemLp (fun x => ∑' n, Q n x) q μ := by
  let : Fact (1 ≤ q) := ⟨hq⟩
  have hmLp (n : ℕ) : MemLp (Q n) q μ := by
    exact (le_tsum (fun n => eLpNorm (Q n) q μ) n).trans_lt hs.lt_top
  let f : ℕ → Lp ℝ q μ := fun n => (hmLp n).toLp (Q n)
  have hn : (∑' n, ‖f n‖ₑ) ≠ ⊤ := by
    rw [show (fun n => ‖f n‖ₑ) = (fun n => eLpNorm (Q n) q μ) from
      funext (fun n => Lp.eNorm_toLp (hmLp n))]
    exact hs
  have he : ⇑(∑' n, f n) =ᵐ[μ] (fun x => ∑' n, Q n x) := by
    filter_upwards [Lp.coeFn_tsum hn, ae_all_iff.2 (fun n => (hmLp n).coeFn_toLp)] with x hx hfx
    rw [hx]
    exact tsum_congr hfx
  exact (memLp_congr_ae he).mp (Lp.memLp (∑' n, f n))

theorem integrable_rpow_tsum_geometric {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ) (hp : 1 ≤ p) (Q : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (Q n)) (hn : ∀ n x, 0 ≤ Q n x)
    (r : ℝ≥0∞) (hr : r < 1)
    (hM : ∀ n, (∫⁻ x, ENNReal.ofReal ((Q n x)^p) ∂μ) ≤ r^n) :
    Integrable (fun x => (∑' n, Q n x)^p) μ := by
  have hp0 : 0 < p := by linarith
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp
  have hq0 : q ≠ 0 := by simp [q, hp0]
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqR : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hgeom n : eLpNorm (Q n) q μ ≤ (r^(1/p))^n := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt (hm n).aestronglyMeasurable, hqR,
      ← ENNReal.rpow_mul_natCast, mul_comm (1/p), ENNReal.rpow_natCast_mul]
    apply ENNReal.rpow_le_rpow ?_ (by positivity)
    convert hM n using 2
    ext x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hn n x), ← ENNReal.ofReal_rpow_of_nonneg (hn n x) hp0.le]
  have hsum : (∑' n, eLpNorm (Q n) q μ) ≠ ⊤ := by
    refine (lt_of_le_of_lt (tsum_le_tsum hgeom) ?_).ne
    rw [ENNReal.tsum_geometric]
    apply ENNReal.inv_lt_top.mpr
    apply tsub_pos_of_lt
    exact ENNReal.rpow_lt_one hr (by positivity)
  have h := (memLp_tsum μ q hq1 Q hsum).integrable_norm_rpow hq0 hqt
  simpa [hqR, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (fun n => hn n _))] using h
end ExcursionLp


namespace ExcursionPerpetuityAtRoot

/-- The actual i.i.d. perpetuity has every strictly sub-root positive moment. -/
theorem perpetuity_integrable_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n x, 0 ≤ A n x)
    (hi : ProbabilityTheory.iIndepFun A μ)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {k p : ℝ} (hp : 0 < p) (hpk : p < k)
    (hkI : Integrable (fun x => (A 0 x)^k) μ)
    (hroot : (∫ x, (A 0 x)^k ∂μ) = 1) :
    Integrable (fun x => (perpetuity A x)^p) μ := by
  obtain ⟨hpi, hpr⟩ := ExcursionStrictMoment.subroot (A 0) (hA 0) (hn 0) hnot hp hpk hkI hroot
  let r := ENNReal.ofReal (∫ x, (A 0 x)^p ∂μ)
  have hr : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (1:ℝ))).mpr hpr
  have hrr : (∫⁻ x, ENNReal.ofReal ((A 0 x)^p) ∂μ) = r :=
    (ofReal_integral_eq_lintegral_ofReal hpi
      (Eventually.of_forall (fun x => Real.rpow_nonneg (hn 0 x) p))).symm
  have hm : Measurable (fun v : ℝ => ENNReal.ofReal (v^p)) :=
    (Real.continuous_rpow_const hp.le).measurable.ennreal_ofReal
  have hM (n : ℕ) : (∫⁻ x, ENNReal.ofReal ((A n x)^p) ∂μ) = r := by
    rw [← lintegral_map hm (hA n), hd, lintegral_map hm (hA 0), hrr]
  let Q : ℕ → Ω → ℝ := fun n x => ∏ i ∈ Finset.range n, A i x
  have hQ (n : ℕ) : Measurable (Q n) := Finset.measurable_prod _ (fun i _ => hA i)
  have hQn (n : ℕ) (x : Ω) : 0 ≤ Q n x := Finset.prod_nonneg (fun i _ => hn i x)
  have hQm (n : ℕ) : (∫⁻ x, ENNReal.ofReal ((Q n x)^p) ∂μ) ≤ r^n :=
    (ExcursionPrefixAE.iid_prefix_moment μ A p hp.le hA hn hi r hM n).le
  rcases le_total p 1 with hp1 | hp1
  · exact ExcursionSmallLp.integrable_small_rpow_tsum_geometric μ Q p hp hp1 hQ hQn r hr hQm
  · exact ExcursionLp.integrable_rpow_tsum_geometric μ p hp1 Q hQ hQn r hr hQm

theorem supercritical_increment_limit_from_root {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n x, 0 ≤ A n x)
    (hi : ProbabilityTheory.iIndepFun A μ)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {k : ℝ} (hk : 1 < k)
    (hkI : Integrable (fun x => (A 0 x)^k) μ)
    (hroot : (∫ x, (A 0 x)^k ∂μ) = 1) :
    Tendsto (fun n => ∫ x, ExcursionIncrement.inc k (partialSum A (n+1) x - 1) ∂μ)
      atTop (𝓝 (∫ x, ExcursionIncrement.inc k (perpetuity A x - 1) ∂μ)) := by
  have hps := prefix_ae_tendsto A hA hn hi hd hnot (zero_lt_one.trans hk) hkI hroot
  apply ExcursionIncrement.limit_supercritical μ k hk.le
  · intro n
    exact ((Finset.measurable_sum _ (fun _ _ => Finset.measurable_prod _ (fun i _ => hA i))).sub
      measurable_const).aestronglyMeasurable
  · intro n
    filter_upwards [hps] with x hx
    constructor
    · apply sub_nonneg.mpr
      unfold partialSum
      rw [Finset.sum_range_succ']
      simp only [Finset.range_zero, Finset.prod_empty]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => hn i x)
    · apply sub_le_sub_right
      apply ge_of_tendsto hx
      filter_upwards [eventually_ge_atTop (n+1)] with m hm
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hm)
        (fun j _ _ => Finset.prod_nonneg (fun i _ => hn i x))
  · simpa only [show ∀ y : ℝ, 1 + (y - 1) = y by intro y; ring] using
      perpetuity_integrable_rpow A hA hn hi hd hnot (p := k-1) (by linarith) (by linarith) hkI hroot
  · filter_upwards [hps] with x hx
    exact (hx.comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds

end ExcursionPerpetuityAtRoot
