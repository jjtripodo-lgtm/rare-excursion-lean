module

public import Mathlib.Analysis.Matrix.Normed
public import ExcursionMatrixPath
public import RareExcursionComposition
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace ExcursionTerminalCorrection

/-- A uniform positive moment suffices; the sequence need not be independent. -/
theorem ae_log_div_of_uniform_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (hn : ∀ i x, 0 ≤ A i x)
    {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hm : ∀ n, (∫⁻ x, ENNReal.ofReal (A n x ^ p) ∂μ) ≤ M) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => Real.log (1 + A n x / s) / (n:ℝ)) atTop (𝓝 0) := by
  let e : ℕ → ℝ := fun k => 1 / ((k:ℝ)+1)
  have he (k) : 0 < e k := by dsimp [e]; positivity
  have hev : ∀ k, ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, A n x ^ p < Real.exp (e k * n) := by
    intro k
    let q := ENNReal.ofReal (Real.exp (-e k))
    have hq : q < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2
        (by rw [← Real.exp_zero, Real.exp_lt_exp]; exact neg_lt_zero.mpr (he k))
    have hbound (n : ℕ) : μ {x | Real.exp (e k * n) ≤ A n x ^ p} ≤ M*q^n := by
      have hh := meas_ge_le_lintegral_div (μ := μ)
        (f := fun x => ENNReal.ofReal (A n x ^ p))
        (((hA n).pow_const p).ennreal_ofReal.aemeasurable)
        (ε := ENNReal.ofReal (Real.exp (e k*n)))
        (by simp [ENNReal.ofReal_eq_zero, not_le_of_gt (Real.exp_pos _)])
        ENNReal.ofReal_ne_top
      have heq : {x | ENNReal.ofReal (Real.exp (e k*n)) ≤ ENNReal.ofReal (A n x ^ p)} =
        {x | Real.exp (e k*n) ≤ A n x ^ p} := by
        ext x
        exact ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (hn n x) _)
      rw [heq] at hh
      refine hh.trans ((ENNReal.div_le_div_right (hm n) _).trans_eq ?_)
      rw [div_eq_mul_inv]
      congr 1
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
        ← Real.exp_neg]
      congr 2
      ring
    have hsum : (∑' n : ℕ, μ {x | Real.exp (e k * n) ≤ A n x ^ p}) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      exact ENNReal.mul_ne_top hM (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hq)))
    filter_upwards [ae_eventually_notMem (μ := μ) hsum] with x hx
    exact hx.mono (fun n hz => lt_of_not_ge hz)
  filter_upwards [ae_all_iff.2 hev] with x hx
  have heLim : Tendsto e atTop (𝓝 0) := by
    have h₁ := tendsto_natCast_atTop_atTop (R := ℝ)
    have h₂ := tendsto_atTop_add_const_right atTop (1:ℝ) h₁
    convert tendsto_inv_atTop_zero.comp h₂ using 1
    funext k
    exact one_div _
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    exact .of_forall (fun n => ha.trans_le
      (div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (hn n x) hs.le))) (by positivity)))
  · intro a ha
    have haa : 0 < p*a/2 := by positivity
    obtain ⟨k,hk⟩ := ((tendsto_order.1 heLim).2 _ haa).exists
    have hC : Tendsto (fun n : ℕ => Real.log (1+1/s) / (n:ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (Real.log (1+1/s))
    filter_upwards [hx k, eventually_gt_atTop (0:ℕ), ((tendsto_order.1 hC).2 (a/2) (by linarith))]
      with n hnx hnp hCN
    have hnR : 0 < (n:ℝ) := by exact_mod_cast hnp
    have hpow : A n x ≤ Real.exp (e k * n / p) := by
      have hh : A n x ^ p ≤ (Real.exp (e k * n / p)) ^ p := by
        rw [← Real.exp_mul, div_mul_cancel₀ _ hp.ne']
        exact hnx.le
      exact (Real.rpow_le_rpow_iff (hn n x) (Real.exp_pos _).le hp).mp hh
    have hxexp : 1 ≤ Real.exp (e k * n / p) := by
      rw [← Real.exp_zero, Real.exp_le_exp]; positivity
    have hlog : Real.log (1+A n x/s) ≤ Real.log (1+1/s) + e k*n/p := by
      have hh : 1+A n x/s ≤ (1+1/s)*Real.exp (e k*n/p) := by
        calc
          _ ≤ Real.exp (e k*n/p) + Real.exp (e k*n/p)/s :=
            add_le_add hxexp (div_le_div_of_nonneg_right hpow hs.le)
          _ = _ := by ring
      have := Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hn n x) hs.le)) hh
      rwa [Real.log_mul ((add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg zero_le_one hs.le)).ne') (Real.exp_pos _).ne', Real.log_exp] at this
    have hh := div_le_div_of_nonneg_right hlog hnR.le
    rw [add_div, show e k * (n:ℝ) / p / n = e k / p by field_simp [hp.ne', hnR.ne']] at hh
    have heK := (div_lt_iff₀ hp).2 (show e k < a/2*p by linarith)
    linarith

end ExcursionTerminalCorrection

namespace ExcursionTerminalCorrection
open ExcursionMatrixPath

theorem ae_actual_terminal
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (hn : ∀ i x, 0 ≤ A i x)
    (hident : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    {s p : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hp : 0 < p)
    (hI : Integrable (fun x => A 0 x ^ p) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ =>
      Real.log (1 + ratio s (stepState s (fun i => A i x) (fun _ => 1) n) / s) /
        (n:ℝ)) atTop (𝓝 0) := by
  have hF : (∫⁻ x, ENNReal.ofReal (A 0 x ^ p) ∂μ) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (.of_forall fun x => Real.rpow_nonneg (hn 0 x) _)).1 hI.2
  have hm (n : ℕ) :
      (∫⁻ x, ENNReal.ofReal (A n x ^ p) ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (A 0 x ^ p) ∂μ := by
    have hm₁ : Measurable (fun a : ℝ => ENNReal.ofReal (a^p)) :=
      (measurable_id.pow_const p).ennreal_ofReal
    simpa only [lintegral_map hm₁ (hA _)] using
      (le_of_eq (congrArg (fun ν => ∫⁻ a, ENNReal.ofReal (a^p) ∂ν) (hident n)))
  filter_upwards [ae_log_div_of_uniform_moment μ A hA hn hs hp _ hF.ne hm] with x hx
  apply (tendsto_add_atTop_iff_nat 1).1
  have hlower (n : ℕ) :
      0 ≤ ratio s (stepState s (fun i => A i x) (fun _ => 1) (n+1)) :=
    div_nonneg (mul_nonneg hs.le ((positive_state hs.le (fun i => A i x)
      (fun i => hn i x) (fun _ => 1) zero_lt_one zero_le_one (n+1)).2))
      ((positive_state hs.le (fun i => A i x) (fun i => hn i x)
        (fun _ => 1) zero_lt_one zero_le_one (n+1)).1.le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx ?_ ?_
  · exact .of_forall (fun n => div_nonneg
      (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (hlower n) hs.le))) (by positivity))
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn₀
    have hnr : (0:ℝ) < n := by exact_mod_cast hn₀
    have hlog := Real.log_le_log
      (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hlower n) hs.le))
      (add_le_add_right (div_le_div_of_nonneg_right
        (terminal_ratio hs hs1 (fun i => A i x) (fun i => hn i x) n) hs.le) 1)
    exact (div_le_div_of_nonneg_right hlog (by positivity)).trans
      (div_le_div_of_nonneg_left (Real.log_nonneg
        (le_add_of_nonneg_right (div_nonneg (hn n x) hs.le))) hnr (by push_cast; linarith))

end ExcursionTerminalCorrection

namespace ExcursionTerminalCorrection
open ExcursionMatrixPath
open scoped Matrix.Norms.Operator NNReal

theorem opNorm_compare_mass (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) : ‖M‖ ≤ matrixMass M ∧ matrixMass M ≤ 2*‖M‖ := by
  let R : Fin 2 → ℝ := fun i => ∑ j, M i j
  have hh : ‖M‖ = max (R 0) (R 1) := by
    rw [Matrix.linfty_opNorm_def, Finset.univ_fin2, Finset.sup_insert, Finset.sup_singleton]
    change (↑(max (∑ j, ‖M 0 j‖₊) (∑ j, ‖M 1 j‖₊)) : ℝ) = _
    simp only [NNReal.coe_max, NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs,
      abs_of_nonneg (hM _ _), R]
  have hsum : matrixMass M = R 0 + R 1 := Fin.sum_univ_two R
  rw [hh,hsum]
  have h₀ : 0 ≤ R 0 := Finset.sum_nonneg (fun j _ => hM 0 j)
  have h₁ : 0 ≤ R 1 := Finset.sum_nonneg (fun j _ => hM 1 j)
  exact ⟨max_le (by linarith) (by linarith),
    by linarith [le_max_left (R 0) (R 1), le_max_right (R 0) (R 1)]⟩

theorem product_nonneg {s : ℝ} (hs : 0 ≤ s) (A : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i)
    (n : ℕ) (i j : Fin 2) : 0 ≤ product s A n i j := by
  induction n generalizing i j with
  | zero =>
    by_cases hin : i = j <;> simp [product, Matrix.one_apply, hin]
  | succ n ih =>
    rw [product, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (by
        unfold transfer
        split <;> split
        · norm_num
        · exact hs
        · exact mul_nonneg hs (hA n)
        · exact hA n) (ih k j)

theorem opNorm_error_div {s : ℝ} (hs : 0 < s)
    (A : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i) :
    Tendsto (fun n : ℕ => (Real.log (matrixMass (product s A n)) -
      Real.log ‖product s A n‖) / (n:ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (Real.log 2)) ?_ ?_
  all_goals
    intro n
    have hm := opNorm_compare_mass _ (product_nonneg hs.le A hA n)
    have hpos : 0 < matrixMass (product s A n) := by
      rw [mass_eq_output, ← stepState_eq_product]
      exact add_pos_of_pos_of_nonneg (positive_state hs.le A hA (fun _ => 1)
        zero_lt_one zero_le_one n).1 (positive_state hs.le A hA
        (fun _ => 1) zero_lt_one zero_le_one n).2
    have hnpos : 0 < ‖product s A n‖ := by linarith [hm.2]
  · exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hnpos hm.1)) (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have h := Real.log_le_log hpos hm.2
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hnpos.ne'] at h
    linarith

end ExcursionTerminalCorrection

namespace ExcursionTerminalCorrection
open ExcursionMatrixPath
open scoped Matrix.Norms.Operator

noncomputable def growth (s : ℝ) (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log ‖product s A n‖ / n

noncomputable def ratioAverage (s : ℝ) (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, Real.log (1 + ratio s (stepState s A (fun _ => 1) i))) / n

/-- On the original one-sided process, normalized true operator-norm
growth and finite ratio-path averages have vanishing difference. -/
theorem ae_growth_sub_average
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (hn : ∀ i x, 0 ≤ A i x)
    (hident : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    {s p : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hp : 0 < p)
    (hI : Integrable (fun x => A 0 x ^ p) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => growth s (fun i => A i x) n -
      ratioAverage s (fun i => A i x) n) atTop (𝓝 0) := by
  filter_upwards [ae_actual_terminal μ A hA hn hident hs hs1 hp hI] with x hx
  have hm := opNorm_error_div hs (fun i => A i x) (fun i => hn i x)
  have hc := hx.sub hm
  rw [sub_zero] at hc
  refine hc.congr (fun n => ?_)
  unfold growth ratioAverage
  rw [product_mass_log hs (fun i => A i x) (fun i => hn i x)]
  ring

end ExcursionTerminalCorrection

namespace ExcursionTerminalCorrection

theorem log_integrable_of_power
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → ℝ) (hA : Measurable A) (hn : ∀ x, 0 ≤ A x)
    {p : ℝ} (hp : 0 < p) (hI : Integrable (fun x => A x ^ p) μ) :
    Integrable (fun x => Real.log (1+A x)) μ := by
  have hB : Integrable (fun x => Real.log 2 + A x ^ p / p) μ :=
    (integrable_const _).add (hI.div_const _)
  refine hB.mono' (Real.measurable_log.comp (measurable_const.add hA)).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith [hn x]))]
  by_cases h : A x ≤ 1
  · exact (Real.log_le_log (by linarith [hn x]) (by linarith)).trans
      (le_add_of_nonneg_right (div_nonneg (Real.rpow_nonneg (hn x) _) hp.le))
  · have ha : 1 < A x := lt_of_not_ge h
    have ha0 : 0 < A x := zero_lt_one.trans ha
    calc
      _ ≤ Real.log (2 * A x) := Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 2 + Real.log (A x) := Real.log_mul (by norm_num) ha0.ne'
      _ ≤ _ := add_le_add_right (Real.log_le_rpow_div (hn x) hp) _

end ExcursionTerminalCorrection

namespace ExcursionTerminalCorrection
open ExcursionMatrixPath

theorem ratio_eq_forced {s : ℝ} (hs : 0 ≤ s)
    (A : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i) (n : ℕ) :
    ratio s (stepState s A (fun _ => 1) n) =
      RareExcursionComposition.forced A (s^2) s n := by
  induction n with
  | zero => simp [ratio, stepState, RareExcursionComposition.forced]
  | succ n ih =>
    have hv := positive_state hs A hA (fun _ => 1) zero_lt_one zero_le_one n
    change ratio s ((transfer s (A n)).mulVec _) = _
    rw [(one_step hs _ hv.1 hv.2).2, ih]
    rfl

end ExcursionTerminalCorrection

namespace ExcursionTerminalCorrection
open scoped Matrix.Norms.Operator

/-- Exact reduction at the manuscript parameter t to the running log average;
the latter is the only limit input. -/
theorem ae_growth_of_forced_average
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (hn : ∀ i x, 0 ≤ A i x)
    (hident : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    {t p L : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (hp : 0 < p)
    (hI : Integrable (fun x => A 0 x ^ p) μ)
    (hlimit : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, Real.log (1 +
        RareExcursionComposition.forced (fun j => A j x) t (Real.sqrt t) i)) /
        (n:ℝ)) atTop (𝓝 L)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => growth (Real.sqrt t) (fun i => A i x) n)
      atTop (𝓝 L) := by
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
  have hsq1 : Real.sqrt t ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht.2
  filter_upwards [ae_growth_sub_average μ A hA hn hident hsq hsq1 hp hI, hlimit]
    with x hd hlim
  have hR : Tendsto (fun n => ratioAverage (Real.sqrt t) (fun i => A i x) n) atTop (𝓝 L) := by
    simpa only [ratioAverage, ratio_eq_forced hsq.le _ (fun _ => hn _ x),
      Real.sq_sqrt ht.1.le] using hlim
  have h := hd.add hR
  simpa only [sub_add_cancel, zero_add] using h

end ExcursionTerminalCorrection
