module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

open MeasureTheory Filter Topology

namespace ExcursionIncrement

noncomputable def inc (k x : ℝ) : ℝ := (1+x)^k-x^k

theorem bounded_subcritical {k x : ℝ} (hk : 0 ≤ k) (hk1 : k ≤ 1) (hx : 0 ≤ x) :
    0 ≤ inc k x ∧ inc k x ≤ 1 := by
  constructor
  · apply sub_nonneg.mpr
    exact Real.rpow_le_rpow hx (by linarith) hk
  · have h := Real.rpow_add_le_add_rpow (a := (1 : ℝ)) (b := x) (by norm_num) hx hk hk1
    rw [Real.one_rpow] at h
    unfold inc
    linarith

theorem limit_of_integrable_majorant {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (k : ℝ) (hk : 0 ≤ k)
    (X : ℕ → Ω → ℝ) (Z B : Ω → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (X n) μ)
    (hB : Integrable B μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖inc k (X n x)‖ ≤ B x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => X n x) atTop (𝓝 (Z x))) :
    Tendsto (fun n => ∫ x, inc k (X n x) ∂μ) atTop
      (𝓝 (∫ x, inc k (Z x) ∂μ)) := by
  have cp := Real.continuous_rpow_const hk
  have ci : Continuous (inc k) := (cp.comp (continuous_const.add continuous_id)).sub cp
  apply tendsto_integral_of_dominated_convergence B
  · intro n
    exact ci.comp_aestronglyMeasurable (hm n)
  · exact hB
  · exact hbound
  · filter_upwards [hlim] with x hx
    exact (ci.continuousAt (x := Z x)).tendsto.comp hx

theorem limit_subcritical {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (k : ℝ) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (X n) μ)
    (hn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ X n x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => X n x) atTop (𝓝 (Z x))) :
    Tendsto (fun n => ∫ x, inc k (X n x) ∂μ) atTop
      (𝓝 (∫ x, inc k (Z x) ∂μ)) := by
  apply limit_of_integrable_majorant μ k hk X Z (fun _ => 1) hm (integrable_const 1)
  · intro n
    filter_upwards [hn n] with x hx
    have hb := bounded_subcritical hk hk1 hx
    simpa [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  · exact hlim

theorem bounded_supercritical {k x : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ x) :
    0 ≤ inc k x ∧ inc k x ≤ k * (1+x)^(k-1) := by
  have hk0 : 0 ≤ k := by linarith
  constructor
  · exact sub_nonneg.mpr (Real.rpow_le_rpow hx (by linarith) hk0)
  · have hc := Real.continuous_rpow_const hk0
    have hd : Differentiable ℝ (fun z : ℝ => z^k) :=
      fun z => (Real.hasDerivAt_rpow_const (x := z) (p := k) (Or.inr hk)).differentiableAt
    obtain ⟨c, hcx, hcsl⟩ := exists_deriv_eq_slope (f := fun z : ℝ => z^k)
      (a := x) (b := 1+x) (by linarith) hc.continuousOn hd.differentiableOn
    rw [ (Real.hasDerivAt_rpow_const (x := c) (p := k) (Or.inr hk)).deriv,
      show 1+x-x = (1:ℝ) by ring, div_one] at hcsl
    rw [inc, ← hcsl]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx.trans hcx.1.le) hcx.2.le (by linarith)) hk0

theorem limit_supercritical {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (k : ℝ) (hk : 1 ≤ k)
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (X n) μ)
    (hn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ X n x ∧ X n x ≤ Z x)
    (hZ : Integrable (fun x => (1 + Z x)^(k-1)) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => X n x) atTop (𝓝 (Z x))) :
    Tendsto (fun n => ∫ x, inc k (X n x) ∂μ) atTop
      (𝓝 (∫ x, inc k (Z x) ∂μ)) := by
  have hk0 : 0 ≤ k := by linarith
  apply limit_of_integrable_majorant μ k hk0 X Z (fun x => k * (1 + Z x)^(k-1)) hm (hZ.const_mul k)
  · intro n
    filter_upwards [hn n] with x hx
    have hb := bounded_supercritical hk hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) (by linarith)) hk0)
  · exact hlim

end ExcursionIncrement
