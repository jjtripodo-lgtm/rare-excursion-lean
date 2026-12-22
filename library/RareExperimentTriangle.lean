module

public import RareRandomizedRiskTransfer
public import Mathlib.Probability.Kernel.Composition.CompNotation

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace RareExperimentTriangle
open RareRandomizedRiskTransfer

theorem kernel_event_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] (μ : Measure X) [IsProbabilityMeasure μ]
    {S : Set Y} (hS : MeasurableSet S) :
    (K ∘ₘ μ).real S = ∫ x, (K x).real S ∂μ := by
  let f (x : X) := (K x).real S
  have mf : Measurable f := (K.measurable_coe hS).ennreal_toReal
  have hf : Test f := ⟨mf,fun x => ⟨ENNReal.toReal_nonneg, by
    change (K x S).toReal ≤ 1
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (by
      rw [← measure_univ (μ := K x)]
      exact measure_mono (subset_univ S))⟩⟩
  rw [Measure.real,Measure.bind_apply hS (Kernel.aemeasurable _),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => (hf.2 x).1) mf.aestronglyMeasurable]
  simp_rw [f,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem contract_events {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] (μ μ' : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {a : ℝ}
    (err : ∀ S, MeasurableSet S → |μ.real S-μ'.real S|≤a)
    {S : Set Y} (hS : MeasurableSet S) :
    |(K ∘ₘ μ).real S - (K ∘ₘ μ').real S|≤a := by
  rw [kernel_event_integral K μ hS,kernel_event_integral K μ' hS]
  apply event_to_test μ μ' err
  exact ⟨(K.measurable_coe hS).ennreal_toReal,fun x => ⟨ENNReal.toReal_nonneg,by
    change (K x S).toReal≤1
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (by
      rw [← measure_univ (μ := K x)]
      exact measure_mono (subset_univ S))⟩⟩

def eventBound {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (ε : ℝ) : Prop :=
  ∀ S, MeasurableSet S → |μ.real S - ν.real S| ≤ ε

theorem chain_bound {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (F : Kernel X Y) (G : Kernel Y Z) [IsMarkovKernel F] [IsMarkovKernel G]
    (P : Measure X) (Q : Measure Y) (R : Measure Z)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {a b : ℝ}
    (e₁ : eventBound (F ∘ₘ P) Q a) (e₂ : eventBound (G ∘ₘ Q) R b) :
    eventBound ((G ∘ₖ F) ∘ₘ P) R (a+b) := by
  intro S hS
  rw [← Measure.comp_assoc]
  exact (abs_sub_le _ ((G ∘ₘ Q).real S) _).trans
    (add_le_add (contract_events G _ Q e₁ hS) (e₂ S hS))

end RareExperimentTriangle
