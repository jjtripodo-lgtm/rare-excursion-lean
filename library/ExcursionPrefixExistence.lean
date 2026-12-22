module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Independence.Integration
public import ExcursionFiniteTiltedMoment

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
namespace ExcursionPrefixAE
theorem prefix_exists_of_fractional_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Q : ℕ → Ω → ℝ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hQ : ∀ n, Measurable (Q n)) (hn : ∀ n x, 0 ≤ Q n x)
    (hM : (∑' n, ∫⁻ x, ENNReal.ofReal ((Q n x)^p) ∂μ) ≠ ⊤) :
    ∀ᵐ x ∂μ, Summable (fun n => Q n x) := by
  let F : ℕ → Ω → ℝ≥0∞ := fun n x => ENNReal.ofReal ((Q n x)^p)
  have hFm : ∀ n, Measurable (F n) := fun n =>
    ((Real.continuous_rpow_const hp).measurable.comp (hQ n)).ennreal_ofReal
  have htop : ∫⁻ x, ∑' n, F n x ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (hFm n).aemeasurable)]
    exact hM
  filter_upwards [ae_lt_top (Measurable.tsum hFm) htop] with x hx
  have hs := ENNReal.summable_toReal hx.ne
  have hpS : Summable (fun n => (Q n x)^p) := by
    convert hs using 1
    ext n
    exact (ENNReal.toReal_ofReal (Real.rpow_nonneg (hn n x) _)).symm
  have hlt : ∀ᶠ n in atTop, (Q n x)^p < 1 :=
    hpS.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hlt
  rw [← summable_nat_add_iff N]
  apply Summable.of_nonneg_of_le (fun n => hn (n+N) x) ?_ ((summable_nat_add_iff N).2 hpS)
  intro n
  have hq : Q (n+N) x ≤ 1 := by
    by_contra! hgt
    have hh := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ)) hgt.le hp
    rw [Real.one_rpow] at hh
    exact (not_lt_of_ge hh) (hN _ (by omega))
  simpa using Real.rpow_le_rpow_of_exponent_ge' (hn (n+N) x) hq hp hp1
theorem prefix_converges_of_geometric_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Q : ℕ → Ω → ℝ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hQ : ∀ n, Measurable (Q n)) (hn : ∀ n x, 0 ≤ Q n x)
    (r : ℝ≥0∞) (hr : r < 1)
    (hM : ∀ n, (∫⁻ x, ENNReal.ofReal ((Q n x)^p) ∂μ) ≤ r^n) :
    ∀ᵐ x ∂μ, Tendsto (fun n => ∑ j ∈ Finset.range n, Q j x) atTop
      (𝓝 (∑' j, Q j x)) := by
  have hS : (∑' n, ∫⁻ x, ENNReal.ofReal ((Q n x)^p) ∂μ) ≠ ⊤ := by
    refine (lt_of_le_of_lt (tsum_le_tsum hM) ?_).ne
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr)
  filter_upwards [prefix_exists_of_fractional_moments μ Q p hp hp1 hQ hn hS] with x hx
  exact hx.hasSum.tendsto_sum_nat

theorem iid_prefix_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Ω → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n x, 0 ≤ A n x)
    (hi : ProbabilityTheory.iIndepFun A μ) (r : ℝ≥0∞)
    (hr : ∀ n, (∫⁻ x, ENNReal.ofReal ((A n x)^p) ∂μ) = r) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal ((∏ j ∈ Finset.range n, A j x)^p) ∂μ) = r^n := by
  let g : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (y^p)
  have hg : Measurable g := (Real.continuous_rpow_const hp).measurable.ennreal_ofReal
  let V : ℕ → Ω → ℝ≥0∞ := fun j => g ∘ A j
  have hv : ∀ j, Measurable (V j) := fun j => hg.comp (hA j)
  have hiv : ProbabilityTheory.iIndepFun V μ := hi.comp (fun _ => g) (fun _ => hg)
  calc
    _ = ∫⁻ x, ∏ j ∈ Finset.range n, V j x ∂μ := by
      apply lintegral_congr
      intro x
      rw [ExcursionFiniteTiltedMoment.prod_rpow_nonnegative _ _ (fun j _ => hn j x)]
      exact ENNReal.ofReal_prod_of_nonneg (fun j _ => Real.rpow_nonneg (hn j x) _)
    _ = ∏ j ∈ Finset.range n, ∫⁻ x, V j x ∂μ :=
      ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hiv hv
    _ = _ := by simp [V, g, Function.comp_def, hr]

theorem iid_perpetuity_converges {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Ω → ℝ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n x, 0 ≤ A n x)
    (hi : ProbabilityTheory.iIndepFun A μ) (r : ℝ≥0∞) (hr : r < 1)
    (hMom : ∀ n, (∫⁻ x, ENNReal.ofReal ((A n x)^p) ∂μ) = r) :
    ∀ᵐ x ∂μ,
      Tendsto (fun n => ∑ j ∈ Finset.range n, ∏ i ∈ Finset.range j, A i x)
        atTop (𝓝 (∑' j, ∏ i ∈ Finset.range j, A i x)) := by
  refine prefix_converges_of_geometric_moments μ (fun n x => ∏ i ∈ Finset.range n, A i x)
    p hp hp1 ?_ ?_ r hr ?_
  · intro n
    exact Finset.measurable_prod _ (fun i _ => hA i)
  · intro n x
    exact Finset.prod_nonneg (fun i _ => hn i x)
  · intro n
    exact (iid_prefix_moment μ A p hp hA hn hi r hMom n).le

end ExcursionPrefixAE
