module

public import Mathlib.MeasureTheory.Group.Convolution
public import ExcursionHarmonicEnergy

@[expose] public section

open MeasureTheory
namespace ExcursionHarmonicEnergy

noncomputable def convolutionPowers (F : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => (convolutionPowers F n).conv F

theorem powers_prob (F : Measure ℝ) [IsProbabilityMeasure F] (n : ℕ) :
    IsProbabilityMeasure (convolutionPowers F n) := by
  induction n with
  | zero =>
    rw [convolutionPowers]
    infer_instance
  | succ n ih =>
    rw [convolutionPowers]
    let _ := ih
    infer_instance

theorem bounded_integral_conv (L F : Measure ℝ) [IsProbabilityMeasure L] [IsProbabilityMeasure F]
    (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    (∫ z, f z ∂L.conv F) = ∫ x, ∫ y, f (x+y) ∂F ∂L := by
  rw [Measure.conv, integral_map measurable_add.aemeasurable hf.aestronglyMeasurable]
  apply integral_prod
  have hh : Measurable (fun p : ℝ × ℝ => f (p.1+p.2)) := hf.comp measurable_add
  exact Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ (fun p => hC (p.1+p.2)))

theorem convolution_harmonic (F : Measure ℝ) [IsProbabilityMeasure F]
    (h : ℝ → ℝ) (hh : Measurable h) (C : ℝ) (hC : ∀ x, |h x| ≤ C)
    (harm : ∀ x, (∫ y, h (x+y) ∂F) = h x) (x : ℝ) (n : ℕ) :
    (∫ y, h (x+y) ∂convolutionPowers F n) = h x := by
  induction n with
  | zero => simp [convolutionPowers, integral_dirac]
  | succ n ih =>
    let _ := powers_prob F n
    rw [convolutionPowers, bounded_integral_conv _ F (fun y => h (x+y))
      (hh.comp (measurable_const.add measurable_id)) C (fun y => hC (x+y)), ← ih]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by simp only [← add_assoc]; exact harm (x+y))

end ExcursionHarmonicEnergy
