module

public import RareSequenceComparison
public import RareFiniteMinimaxValue

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ProbabilityTheory
namespace RareSequenceComparison
open RareRandomizedRiskTransfer RareExperimentTriangle

theorem compare_risk_limit {ι Θ Y : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [MeasurableSpace Y] {F : Filter ι} (P : ∀ i, Θ → Measure (X i))
    (Q : Θ → Measure Y) (B C : Set Θ) (hCB : C ⊆ B) (hC : C.Nonempty)
    (t₀ : Θ) (ht₀ : t₀ ∈ B) (hP : ∀ᶠ i in F, ∀ t ∈ B, IsProbabilityMeasure (P i t))
    (hQ : ∀ t ∈ B, IsProbabilityMeasure (Q t))
    (hc : ∀ ε > 0, ∀ᶠ i in F, compare (P i) Q B ε) :
    Tendsto (fun i => value (P i t₀) (fun t : C => P i t)) F
      (𝓝 (value (Q t₀) (fun t : C => Q t))) := by
  have : Nonempty C := hC.to_subtype
  apply Metric.tendsto_nhds.2
  intro ε he
  filter_upwards [hP,hc (ε/4) (by positivity)] with i hPi hi
  obtain ⟨K,L,hK,hL,hKL⟩ := hi
  let P₀ := P i t₀
  let Q₀ := Q t₀
  let P₁ (t : C) := P i t
  let Q₁ (t : C) := Q t
  let : IsProbabilityMeasure P₀ := hPi t₀ ht₀
  let : IsProbabilityMeasure Q₀ := hQ t₀ ht₀
  let : ∀ t, IsProbabilityMeasure (P₁ t) := fun t => hPi t (hCB t.property)
  let : ∀ t, IsProbabilityMeasure (Q₁ t) := fun t => hQ t (hCB t.property)
  have hh := value_abs_le_of_kernels K L P₀ P₁ Q₀ Q₁
    (hKL t₀ ht₀).1 (fun t => (hKL t (hCB t.property)).1)
    (hKL t₀ ht₀).2 (fun t => (hKL t (hCB t.property)).2)
  rw [Real.dist_eq]
  exact hh.trans_lt (by linarith)

end RareSequenceComparison
