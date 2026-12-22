module

public import ExcursionHarmonicJensen
public import ExcursionHarmonicAverages

@[expose] public section

open MeasureTheory Set Filter Topology
namespace ExcursionHarmonicEnergy

/-- Bounded continuous harmonic functions are constant when the increment
support generates a dense subgroup. This proof uses one-step energy and
Jensen on actual convolution powers; no permutation zero-one law. -/
theorem harmonic_constant (F : Measure ℝ) [IsProbabilityMeasure F]
    (h : ℝ → ℝ) (hc : Continuous h) (C : ℝ) (hC : ∀ x, |h x| ≤ C)
    (harm : ∀ x, (∫ y, h (x+y) ∂F) = h x)
    (S : Set ℝ) (hd : Dense (AddSubgroup.closure S : Set ℝ))
    (hs : ∀ w ∈ S, ∀ U ∈ 𝓝 w, F U ≠ 0) :
    ∀ a b, h a = h b := by
  let ν := convolutionPowers F
  let _ : ∀ n, IsProbabilityMeasure (ν n) := powers_prob F
  let b := fun x n => ∫ s, (h (x+s))^2 ∂(ν n)
  have hb (x : ℝ) (n : ℕ) : b x n ≤ C^2 := by
    have hm : Measurable (fun s : ℝ => (h (x+s))^2) :=
      (hc.measurable.comp (measurable_const.add measurable_id)).pow_const 2
    have hbd (s : ℝ) : (h (x+s))^2 ≤ C^2 := by
      nlinarith [hC (x+s), abs_nonneg (h (x+s)), sq_abs (h (x+s))]
    have hI : Integrable (fun s : ℝ => (h (x+s))^2) (ν n) :=
      Integrable.of_bound hm.aestronglyMeasurable (C^2)
        (ae_of_all _ fun s => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd s)
    simpa [b] using integral_mono hI (integrable_const (C^2)) hbd
  have he (x : ℝ) (n : ℕ) :
      (∫ z : ℝ × ℝ, (h (x+z.1+z.2)-h (x+z.1))^2 ∂(ν n).prod F) =
         b x (n+1) - b x n := by
    let g := fun y : ℝ => h (x+y)
    have hg : Measurable g := hc.measurable.comp (measurable_const.add measurable_id)
    have hgh (y : ℝ) : (∫ w, g (y+w) ∂F) = g y := by
      unfold g
      simpa only [← add_assoc] using harm (x+y)
    have e := energy_step (ν n) F g hg C (fun y => hC (x+y)) hgh
    simp only [g, ← add_assoc] at e
    unfold b
    change _ = (∫ y, h (x+y)^2 ∂(ν n).conv F) - _
    rw [Measure.conv, integral_map measurable_add.aemeasurable (hg.pow_const 2).aestronglyMeasurable]
    simpa only [g, ← add_assoc] using e
  apply ExcursionHarmonic.bounded_harmonic_constant_of_energy F ν h hc C hC
    (fun n y => convolution_harmonic F h hc.measurable C hC harm y n)
    b ?_ (fun x => ⟨C^2,Set.forall_mem_range.mpr (hb x)⟩) he S hd hs
  intro x
  apply monotone_nat_of_le_succ
  intro n
  apply sub_nonneg.mp
  rw [← he x n]
  exact integral_nonneg (fun _ => sq_nonneg _)

end ExcursionHarmonicEnergy
