module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace ExcursionIndependentTilt

theorem pi_density {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : Ω → ℝ≥0∞) (mg : Measurable g) (hν : ν = μ.withDensity g) :
    (Measure.pi (fun _ : ι => μ)).withDensity (fun w : ι → Ω => ∏ i, g (w i)) =
      Measure.pi (fun _ : ι => ν) := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  have hS : MeasurableSet (univ.pi s) := MeasurableSet.pi countable_univ (fun i _ => hs i)
  let X (i : ι) (w : ι → Ω) := (s i).indicator g (w i)
  have mX i : Measurable ((s i).indicator g) := mg.indicator (hs i)
  have hX : iIndepFun X (Measure.pi (fun _ : ι => μ)) :=
    iIndepFun_pi (X := fun i => (s i).indicator g) (fun i => (mX i).aemeasurable)
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  calc
    _ = ∫⁻ w, ∏ i, X i w ∂Measure.pi (fun _ : ι => μ) := by
      apply lintegral_congr
      intro w
      by_cases hw : w ∈ univ.pi s
      · rw [indicator_of_mem hw]
        have hwi := mem_univ_pi.mp hw
        exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hwi i) _).symm
      · rw [indicator_of_notMem hw]
        obtain ⟨i, hi⟩ : ∃ i, w i ∉ s i := by simpa only [mem_univ_pi, not_forall] using hw
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
    _ = ∏ i, ∫⁻ w, X i w ∂Measure.pi (fun _ : ι => μ) :=
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ X hX
        (fun i => (mX i).comp (measurable_pi_apply i))
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      have hpres := measurePreserving_eval (fun _ : ι => μ) i
      rw [hν, withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
      exact hpres.lintegral_comp (mX i)

end ExcursionIndependentTilt
