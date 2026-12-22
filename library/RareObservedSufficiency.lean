module

public import RareDensityLift
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.WithDensity

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace RareObservedSufficiency

/-- For a likelihood which is a function of the observation, the deterministic
observation and the conditional null law are exact randomizations in both directions. -/
theorem exact_observation_sufficiency {Ω Ξ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace Ξ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → Ξ) (mF : Measurable F) (L : Ω → ℝ≥0∞) (G : Ξ → ℝ≥0∞)
    (mG : Measurable G) (he : L =ᵐ[μ] G ∘ F) :
    (Kernel.deterministic F mF ∘ₘ μ.withDensity L = (μ.map F).withDensity G) ∧
    (condDistrib (id : Ω → Ω) F μ ∘ₘ (μ.map F).withDensity G = μ.withDensity L) := by
  have e : μ.withDensity L = μ.withDensity (G ∘ F) := withDensity_congr_ae he
  rw [e]
  constructor
  · rw [Measure.deterministic_comp_eq_map mF]
    exact RareDensityLift.map_density_comp ⟨mF,rfl⟩ G mG
  · have hfid : Measurable (fun w : Ω => (F w,w)) := mF.prodMk measurable_id
    rw [← Measure.snd_compProd, Measure.withDensity_compProd mG,
      compProd_map_condDistrib mF.aemeasurable measurable_id.aemeasurable]
    have eP := RareDensityLift.map_density_comp
      (μ := μ) (ν := μ.map (fun w : Ω => (F w,w))) (f := fun w : Ω => (F w,w))
      ⟨hfid,rfl⟩ (fun z : Ξ × Ω => G z.1) (mG.comp measurable_fst)
    change (((μ.map (fun w : Ω => (F w,w))).withDensity
      (fun z : Ξ × Ω => G z.1)).map Prod.snd) = _
    rw [← eP, Measure.map_map measurable_snd hfid]
    exact Measure.map_id

/-- The kernels are common across the whole parameter family. -/
theorem exact_observation_family {Ω Ξ Θ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace Ξ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → Ξ) (mF : Measurable F) (L : Θ → Ω → ℝ≥0∞) (G : Θ → Ξ → ℝ≥0∞)
    (mG : ∀ θ, Measurable (G θ)) (he : ∀ θ, L θ =ᵐ[μ] G θ ∘ F) :
    ∃ (K : Kernel Ω Ξ) (J : Kernel Ξ Ω),
      IsMarkovKernel K ∧ IsMarkovKernel J ∧ ∀ θ,
      (K ∘ₘ μ.withDensity (L θ) = (μ.map F).withDensity (G θ)) ∧
      (J ∘ₘ (μ.map F).withDensity (G θ) = μ.withDensity (L θ)) :=
  ⟨Kernel.deterministic F mF,condDistrib id F μ,inferInstance,inferInstance,
    fun θ => exact_observation_sufficiency μ F mF (L θ) (G θ) (mG θ) (he θ)⟩

end RareObservedSufficiency
