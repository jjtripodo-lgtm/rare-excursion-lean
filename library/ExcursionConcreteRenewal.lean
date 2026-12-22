module

public import ExcursionHarmonicAverages
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
namespace ExcursionRenewalEquation
open ExcursionHarmonicEnergy

noncomputable def convolutionAt (F : Measure ℝ) (f : ℝ → ℝ≥0∞) (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, f (z-w) ∂F

/-- The actual convolution iterates, with the remainder kept nonnegative. -/
theorem concrete_iteration (F : Measure ℝ) [IsProbabilityMeasure F]
    (f ψ : ℝ → ℝ≥0∞) (hf : Measurable f) (hψ : Measurable ψ)
    (h : ∀ z, f z = ψ z + convolutionAt F f z) (z : ℝ) (n : ℕ) :
    f z = (∑ j ∈ Finset.range n, convolutionAt (convolutionPowers F j) ψ z) +
      convolutionAt (convolutionPowers F n) f z := by
  induction n with
  | zero =>
    rw [convolutionPowers]
    simp [convolutionAt]
  | succ n ih =>
    let G := convolutionPowers F n
    have hn : convolutionAt G f z = convolutionAt G ψ z + convolutionAt (G.conv F) f z := by
      unfold convolutionAt
      calc
        _ = ∫⁻ w, ψ (z-w) + (∫⁻ a, f ((z-w)-a) ∂F) ∂G :=
          lintegral_congr (fun w => h (z-w))
        _ = (∫⁻ w, ψ (z-w) ∂G) + ∫⁻ w, ∫⁻ a, f (z-(w+a)) ∂F ∂G := by
          rw [lintegral_add_left (show Measurable (fun w : ℝ => ψ (z-w)) from hψ.comp (measurable_const.sub measurable_id)) _]
          congr 1
          simp only [sub_sub]
        _ = _ := by rw [Measure.lintegral_conv (show Measurable (fun w : ℝ => f (z-w)) from hf.comp (measurable_const.sub measurable_id))]
    rw [convolutionPowers, Finset.sum_range_succ, ih, hn, add_assoc]

theorem from_convolution_iteration (F : Measure ℝ) [IsProbabilityMeasure F]
    (f ψ : ℝ → ℝ≥0∞) (hf : Measurable f) (hψ : Measurable ψ)
    (h : ∀ z, f z = ψ z + convolutionAt F f z)
    (z : ℝ) (hz : Tendsto (fun n => convolutionAt (convolutionPowers F n) f z) atTop (𝓝 0)) :
    f z = convolutionAt (Measure.sum (convolutionPowers F)) ψ z := by
  let q := fun j => convolutionAt (convolutionPowers F j) ψ z
  have hq := (CompleteLattice.summable.hasSum (f := q)).tendsto_sum_nat
  have hs := hq.add hz
  rw [add_zero] at hs
  have he := (hs.congr (fun n => (concrete_iteration F f ψ hf hψ h z n).symm))
  have hc : Tendsto (fun _ : ℕ => f z) atTop (𝓝 (f z)) := tendsto_const_nhds
  have hq' : f z = ∑' j, q j := tendsto_nhds_unique hc he
  unfold convolutionAt
  rw [lintegral_sum_measure]
  exact hq'

end ExcursionRenewalEquation
