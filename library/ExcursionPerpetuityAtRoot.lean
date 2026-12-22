module

public import ExcursionPrefixExistence
public import ExcursionStrictMoment
public import ExcursionIncrement

@[expose] public section

open MeasureTheory Filter Topology
namespace ExcursionPerpetuityAtRoot

noncomputable def partialSum (A : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, ∏ i ∈ Finset.range j, A i x

noncomputable def perpetuity (A : ℕ → Ω → ℝ) (x : Ω) : ℝ :=
  ∑' j, ∏ i ∈ Finset.range j, A i x

/-- For general-support iid nonnegative multipliers, a finite positive moment
root for a nonconstant law is enough for almost sure convergence of S_n. -/
theorem prefix_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n x, 0 ≤ A n x)
    (hi : ProbabilityTheory.iIndepFun A μ)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {k : ℝ} (hk : 0 < k) (hkI : Integrable (fun x => (A 0 x)^k) μ)
    (hroot : (∫ x, (A 0 x)^k ∂μ) = 1) :
    ∀ᵐ x ∂μ, Tendsto (fun n => partialSum A n x) atTop (𝓝 (perpetuity A x)) := by
  let p := min (k/2) 1
  have hp : 0 < p := lt_min (by positivity) zero_lt_one
  have hp1 : p ≤ 1 := min_le_right _ _
  have hpk : p < k := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨hpi, hpr⟩ := ExcursionStrictMoment.subroot (A 0) (hA 0) (hn 0) hnot hp hpk hkI hroot
  let r := ENNReal.ofReal (∫ x, (A 0 x)^p ∂μ)
  have hr : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (1:ℝ))).mpr hpr
  have hrr : (∫⁻ x, ENNReal.ofReal ((A 0 x)^p) ∂μ) = r :=
    (ofReal_integral_eq_lintegral_ofReal hpi
      (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (hn 0 x) p))).symm
  have hm : Measurable (fun v : ℝ => ENNReal.ofReal (v^p)) :=
    (Real.continuous_rpow_const hp.le).measurable.ennreal_ofReal
  have hM (n : ℕ) : (∫⁻ x, ENNReal.ofReal ((A n x)^p) ∂μ) = r := by
    rw [← lintegral_map hm (hA n), hd, lintegral_map hm (hA 0), hrr]
  exact ExcursionPrefixAE.iid_perpetuity_converges μ A p hp.le hp1 hA hn hi r hr hM

end ExcursionPerpetuityAtRoot

namespace ExcursionPerpetuityAtRoot

/-- Actual prefix increments converge in expectation for 0<k≤1, under
the matrix theorem's moment-root assumption, without assuming any tail law. -/
theorem subcritical_increment_limit_from_root {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n x, 0 ≤ A n x)
    (hi : ProbabilityTheory.iIndepFun A μ)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1)
    (hkI : Integrable (fun x => (A 0 x)^k) μ)
    (hroot : (∫ x, (A 0 x)^k ∂μ) = 1) :
    Tendsto (fun n => ∫ x, ExcursionIncrement.inc k (partialSum A (n+1) x - 1) ∂μ)
      atTop (𝓝 (∫ x, ExcursionIncrement.inc k (perpetuity A x - 1) ∂μ)) := by
  apply ExcursionIncrement.limit_subcritical μ k hk.le hk1
  · intro n
    exact ((Finset.measurable_sum _ (fun _ _ => Finset.measurable_prod _ (fun i _ => hA i))).sub
      measurable_const).aestronglyMeasurable
  · intro n
    filter_upwards with x
    apply sub_nonneg.mpr
    unfold partialSum
    rw [Finset.sum_range_succ']
    simp only [Finset.range_zero, Finset.prod_empty]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => hn i x)
  · filter_upwards [prefix_ae_tendsto A hA hn hi hd hnot hk hkI hroot] with x hx
    exact (hx.comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds

end ExcursionPerpetuityAtRoot
