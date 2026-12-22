module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology
namespace ExcursionInverseProfile

noncomputable def integralProfile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : ℕ → Ω → ℝ) (κ C : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  C * ∫ w, max (u-z n w) 0 ^ κ ∂μ

private theorem inCompact {u z R : ℝ} (hu : u ∈ Icc 0 R) (hz : 0 ≤ z) :
    max (u-z) 0 ∈ Icc 0 R :=
  ⟨le_max_right _ _, max_le (by linarith [hu.2]) (hu.1.trans hu.2)⟩

private theorem integrableKernel {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Ω → ℝ)
    (mz : Measurable z) (hz : ∀ w, 0 ≤ z w)
    {κ u R : ℝ} (hκ : 0 ≤ κ) (hu : u ∈ Icc 0 R) :
    Integrable (fun w => max (u-z w) 0 ^ κ) μ := by
  apply Integrable.of_bound _ (R ^ κ) _
  · exact ((Real.continuous_rpow_const hκ).measurable.comp
      ((measurable_const.sub mz).max measurable_const)).aestronglyMeasurable
  · exact ae_of_all _ fun w => by
      have hw := inCompact hu (hz w)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hw.1 _)]
      exact Real.rpow_le_rpow hw.1 hw.2 hκ

private theorem tendstoProfile {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : ℕ → Ω → ℝ)
    (mz : ∀ n, Measurable (z n)) (hz : ∀ n w, 0 ≤ z n w)
    (hmono : ∀ w, Monotone (fun n => z n w))
    {κ C u : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hu : 0 ≤ u) :
    Tendsto (fun n => integralProfile μ z κ C n u) atTop
      (𝓝 (⨅ n, integralProfile μ z κ C n u)) := by
  have hi n := integrableKernel μ (z n) (mz n) (hz n) hκ
    (show u ∈ Icc 0 u from ⟨hu, le_rfl⟩)
  apply tendsto_atTop_ciInf
  · intro n m hnm
    apply mul_le_mul_of_nonneg_left _ hC
    refine integral_mono (hi m) (hi n) fun w => ?_
    exact Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max (sub_le_sub_left (hmono w hnm) _) le_rfl) hκ
  · refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact mul_nonneg hC (integral_nonneg fun w =>
      Real.rpow_nonneg (le_max_right _ _) _)

/-- The scalar fixed-depth profile tends to a continuous limit on a compact interval
of the inverse threshold. No integrability of the inverse perpetuity is needed. -/
theorem compact_profile {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : ℕ → Ω → ℝ)
    (mz : ∀ n, Measurable (z n)) (hz : ∀ n w, 0 ≤ z n w)
    (hmono : ∀ w, Monotone (fun n => z n w))
    {κ C R : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C) :
    let H := fun u => ⨅ n, integralProfile μ z κ C n u
    UniformContinuousOn H (Icc 0 R) ∧
      ∀ u ∈ Icc 0 R, Tendsto (fun n => integralProfile μ z κ C n u) atTop (𝓝 (H u)) := by
  dsimp only
  refine ⟨Metric.uniformContinuousOn_iff.mpr ?_, fun _ hu =>
    tendstoProfile μ z mz hz hmono hκ hC hu.1⟩
  intro ε hε
  have hη : 0 < ε / (2*(1+C)) := div_pos hε (by positivity)
  have hucont := isCompact_Icc.uniformContinuousOn_of_continuous
    (Real.continuous_rpow_const hκ).continuousOn (s := Icc (0:ℝ) R)
  obtain ⟨δ,hδ,hδimp⟩ := Metric.uniformContinuousOn_iff.mp hucont _ hη
  refine ⟨δ,hδ,?_⟩
  intro u hu v hv huv
  have upper n : dist (integralProfile μ z κ C n u) (integralProfile μ z κ C n v)
      ≤ C * (ε/(2*(1+C))) := by
    have hi := integrableKernel μ (z n) (mz n) (hz n) hκ hu
    have hj := integrableKernel μ (z n) (mz n) (hz n) hκ hv
    simp only [integralProfile, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hC]
    apply mul_le_mul_of_nonneg_left _ hC
    rw [← integral_sub hi hj]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono (hi.sub hj).abs (integrable_const (ε/(2*(1+C)))) fun w => ?_).trans_eq ?_
    · rw [Pi.sub_apply, ← Real.dist_eq]
      apply (hδimp _ (inCompact hu (hz n w)) _ (inCompact hv (hz n w)) ?_).le
      rw [Real.dist_eq] at huv ⊢
      exact (abs_max_sub_max_le_abs _ _ _).trans_lt (by rwa [sub_sub_sub_cancel_right])
    · simp
  have hlimu := tendstoProfile μ z mz hz hmono hκ hC hu.1
  have hlimv := tendstoProfile μ z mz hz hmono hκ hC hv.1
  have hs := le_of_tendsto (hlimu.dist hlimv) (Eventually.of_forall upper)
  refine hs.trans_lt ?_
  have haux : C * (ε/(2*(1+C))) ≤ ε/2 := by
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < 2*(1+C) by positivity)]
    nlinarith
  linarith

end ExcursionInverseProfile
