module

public import RareLeCamWeakBoxes
public import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace RareFiniteCharacteristicGrid

abbrev Grid (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Turning log likelihoods into likelihoods is continuous on a fixed finite
grid. No moving-grid convergence or moment estimates are assumed here. -/
def toLikelihood {k : ℕ} (x : Grid k) (j : Fin k) : ℝ := Real.exp (x.ofLp j)

theorem continuous_toLikelihood (k : ℕ) : Continuous (@toLikelihood k) := by
  apply continuous_pi
  intro j
  exact Real.continuous_exp.comp
    ((continuous_apply j).comp (PiLp.continuous_ofLp _ (fun _ : Fin k => ℝ)))

/-- Lévy's continuity theorem on the exact fixed grid, followed by the
continuous map theorem in its bounded-test form. Allows different original
raw observation spaces at each horizon. -/
theorem likelihood_tests
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν] {k : ℕ}
    (U : ∀ n, Ω n → Grid k) (V : Ω₀ → Grid k)
    (hU : ∀ n, Measurable (U n)) (hV : Measurable V)
    (h : ∀ t : Grid k, Tendsto (fun n => charFun ((μ n).map (U n)) t) atTop
      (𝓝 (charFun (ν.map V) t)))
    (g : (Fin k → ℝ) → ℝ) (hg : Continuous g) (B : ℝ) (hB : ∀ x, |g x| ≤ B) :
    Tendsto (fun n => ∫ ω, g (toLikelihood (U n ω)) ∂(μ n)) atTop
      (𝓝 (∫ ω, g (toLikelihood (V ω)) ∂ν)) := by
  have H := TendstoInDistribution.of_tendsto_charFun (fun n => (hU n).aemeasurable)
    hV.aemeasurable h
  let f : BoundedContinuousFunction (Grid k) ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (g ∘ toLikelihood) (hg.comp (continuous_toLikelihood k)) B
    (fun x => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hB (toLikelihood x))
  have HH := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp H.tendsto) f
  have h₁ (n : ℕ) : (∫ x, f x ∂((μ n).map (U n))) = ∫ x, g (toLikelihood (U n x)) ∂(μ n) :=
    integral_map (hU n).aemeasurable f.continuous.measurable.aestronglyMeasurable
  have h₂ : (∫ x, f x ∂(ν.map V)) = ∫ x, g (toLikelihood (V x)) ∂ν :=
    integral_map hV.aemeasurable f.continuous.measurable.aestronglyMeasurable
  simpa only [ProbabilityMeasure.coe_mk,h₁,h₂] using HH

/-- Fixed-grid characteristic convergence suffices for the actual preimage
cell masses used by the finite-grid comparison. Only null boundaries need to
be excluded, not every atom of the likelihood laws. -/
theorem likelihood_counts
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν] {k : ℕ}
    (U : ∀ n, Ω n → Grid k) (V : Ω₀ → Grid k)
    (hU : ∀ n, Measurable (U n)) (hV : Measurable V)
    (h : ∀ t : Grid k, Tendsto (fun n => charFun ((μ n).map (U n)) t) atTop
      (𝓝 (charFun (ν.map V) t)))
    (facets : List ((Fin k → ℝ) → ℝ)) (hc : ∀ g ∈ facets, Continuous g)
    (A : Set (Fin k → ℝ)) (hA : MeasurableSet A)
    (hpos : ∀ x, (∀ g ∈ facets, 0 < g x) → x ∈ A)
    (hneg : ∀ x ∈ A, ∀ g ∈ facets, 0 ≤ g x)
    (hzero : ∀ g ∈ facets, ν {x | g (toLikelihood (V x)) = 0} = 0) :
    Tendsto (fun n => (μ n).real ((toLikelihood ∘ U n) ⁻¹' A)) atTop
      (𝓝 (ν.real ((toLikelihood ∘ V) ⁻¹' A))) := by
  apply RareLeCamQuantization.tendsto_pullback_counts_of_finite_facets μ ν
    (fun n => toLikelihood ∘ U n) (toLikelihood ∘ V)
    (fun n => (continuous_toLikelihood k).measurable.comp (hU n))
    ((continuous_toLikelihood k).measurable.comp hV) facets hc A hA hpos hneg hzero
  rintro f hf ⟨B,hB⟩
  exact likelihood_tests μ ν U V hU hV h f hf B hB

end RareFiniteCharacteristicGrid
