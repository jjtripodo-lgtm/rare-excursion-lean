module

public import RareStationaryScheduleFactors
public import RareSequenceComparison
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
namespace RareAncillaryExact
open RareSequenceComparison RareExperimentTriangle

noncomputable def addNoise {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) : Kernel X (X × Y) := Kernel.id ×ₖ Kernel.const X ν

theorem addNoise_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν] :
    addNoise ν ∘ₘ μ = μ.prod ν := by
  rw [addNoise,← Measure.compProd_eq_comp_prod,Measure.compProd_const]

/-- Dropping and independently redrawing a fixed ancillary is a reversible
operation on experiments. The witnessing kernels need not know the parameter. -/
theorem exact_ancillary {Θ X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (P : Θ → Measure X) (Q : Θ → Measure Y) (V : Measure Z) [IsProbabilityMeasure V]
    (e : X ≃ᵐ Y × Z) (T : Set Θ)
    (hQ : ∀ t ∈ T, IsProbabilityMeasure (Q t))
    (hh : ∀ t ∈ T, (P t).map e = (Q t).prod V) :
    compare P Q T 0 := by
  let F : Kernel X Y := Kernel.deterministic (Prod.fst ∘ e) (measurable_fst.comp e.measurable)
  let G : Kernel Y X := Kernel.deterministic e.symm e.symm.measurable ∘ₖ addNoise V
  have hN : IsMarkovKernel (addNoise (X := Y) V) := by unfold addNoise; infer_instance
  refine ⟨F,G,inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _)),?_,?_⟩
  · dsimp only [G]
    infer_instance
  intro t ht
  let := hQ t ht
  have hF : F ∘ₘ P t = Q t := by
    dsimp only [F]
    rw [Measure.deterministic_comp_eq_map,← Measure.map_map measurable_fst e.measurable,
      hh t ht]
    exact measurePreserving_fst.map_eq
  have hG : G ∘ₘ Q t = P t := by
    dsimp only [G]
    rw [← Measure.comp_assoc,addNoise_comp,Measure.deterministic_comp_eq_map,
      ← hh t ht,Measure.map_map e.symm.measurable e.measurable]
    simp
  simp only [hF,hG,eventBound,sub_self,abs_zero,le_refl,implies_true,and_self]

end RareAncillaryExact
