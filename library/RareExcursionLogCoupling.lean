module

public import ExcursionCoupling
public import ExcursionPrefixExistence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace RareExcursionLogCoupling
open RareExcursionComposition

theorem log1p_control {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.log (1+x) - Real.log (1+y)| ≤ |x-y| := by
  have hposx : 0 < 1+x := by linarith
  have hposy : 0 < 1+y := by linarith
  have aux : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → v ≤ u →
      Real.log (1+u) - Real.log (1+v) ≤ u-v := by
    intro u v hu hv huv
    have hu' : 0 < 1+u := by linarith
    have hv' : 0 < 1+v := by linarith
    rw [← Real.log_div hu'.ne' hv'.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hu' hv')).trans
    have hd : (1+u)/(1+v)-1 = (u-v)/(1+v) := by
      field_simp [hv'.ne']
      ring
    rw [hd]
    exact div_le_self (sub_nonneg.mpr huv) (by linarith)
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr
        (Real.log_le_log hposy (show 1+y ≤ 1+x by linarith)))]
    exact aux _ _ hx hy h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr
        (Real.log_le_log hposx (show 1+x ≤ 1+y by linarith)))]
    simpa only [neg_sub] using aux _ _ hy hx h

noncomputable def logS (A : ℕ → ℝ) (t y : ℝ) (n : Nat) :=
  ∑ j ∈ Finset.range n, Real.log (1 + forced A t y j)

theorem log_budget {A : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j) {t x y : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : Nat) :
    |logS A t x n - logS A t y n| ≤ (∑ j ∈ Finset.range n, prod A j) * |x-y| := by
  induction n with
  | zero => simp [logS]
  | succ n ih =>
    simp only [logS, Finset.sum_range_succ] at ih ⊢
    rw [show ((∑ j ∈ Finset.range n, Real.log (1 + forced A t x j)) +
      Real.log (1+forced A t x n) -
      ((∑ j ∈ Finset.range n, Real.log (1 + forced A t y j)) +
      Real.log (1+forced A t y n))) =
      ((∑ j ∈ Finset.range n, Real.log (1 + forced A t x j)) -
      (∑ j ∈ Finset.range n, Real.log (1 + forced A t y j))) +
      (Real.log (1+forced A t x n)-Real.log (1+forced A t y n)) by ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add ih
      ((log1p_control (forced_nonneg A hA ht0 hx n) (forced_nonneg A hA ht0 hy n)).trans
        (ExcursionCoupling.forced_synchronous hA ht0 ht1 hx hy n)))


theorem prefix_prod (A : ℕ → ℝ) (n : Nat) : prod A n = ∏ j ∈ Finset.range n, A j := by
  induction n with
  | zero => simp [prod]
  | succ n ih => rw [prod, ih, Finset.prod_range_succ, mul_comm]

theorem iid_log_budget {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (A j)) (hA : ∀ j ω, 0 ≤ A j ω)
    (hi : ProbabilityTheory.iIndepFun A μ) (r : ℝ≥0∞)
    (hr : ∀ j, (∫⁻ ω, ENNReal.ofReal (A j ω) ∂μ) = r)
    {t x y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : Nat) :
    (∫⁻ ω, ENNReal.ofReal |logS (fun j => A j ω) t x n -
      logS (fun j => A j ω) t y n| ∂μ) ≤
      ENNReal.ofReal |x-y| * ∑ j ∈ Finset.range n, r^j := by
  let V : ℕ → Ω → ℝ≥0∞ := fun j ω => ENNReal.ofReal (prod (fun i => A i ω) j)
  have hv : ∀ j, Measurable (V j) := by
    intro j
    dsimp [V]
    simp_rw [prefix_prod]
    exact (Finset.measurable_prod _ (fun i _ => hm i)).ennreal_ofReal
  have hE : ∀ j, (∫⁻ ω, V j ω ∂μ) = r^j := by
    intro j
    simpa [V, prefix_prod] using
      ExcursionPrefixAE.iid_prefix_moment μ A 1 zero_le_one hm hA hi r
        (by simpa using hr) j
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal |x-y| * (∑ j ∈ Finset.range n, V j ω) ∂μ := by
      apply lintegral_mono
      intro ω
      have hb := ENNReal.ofReal_le_ofReal (log_budget (fun j => hA j ω) ht0 ht1 hx hy n)
      rw [mul_comm, ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun j _ => prod_nonneg _ (fun i => hA i ω) j)] at hb
      exact hb
    _ = _ := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun j _ => hv j)),
        lintegral_finsetSum _ (fun j _ => hv j)]
      simp only [hE]

theorem iid_log_uniform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (A j)) (hA : ∀ j ω, 0 ≤ A j ω)
    (hi : ProbabilityTheory.iIndepFun A μ) (r : ℝ≥0∞)
    (hr : ∀ j, (∫⁻ ω, ENNReal.ofReal (A j ω) ∂μ) = r)
    {t x y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : Nat) :
    (∫⁻ ω, ENNReal.ofReal |logS (fun j => A j ω) t x n -
      logS (fun j => A j ω) t y n| ∂μ) ≤
      ENNReal.ofReal |x-y| * (1-r)⁻¹ := by
  refine (iid_log_budget μ A hm hA hi r hr ht0 ht1 hx hy n).trans ?_
  have hb : (∑ j ∈ Finset.range n, r^j) ≤ (1-r)⁻¹ := by
    rw [← ENNReal.tsum_geometric, tsum_eq_iSup_sum]
    exact le_iSup (fun s : Finset ℕ => ∑ j ∈ s, r^j) (Finset.range n)
  exact mul_le_mul_right hb _
end RareExcursionLogCoupling
