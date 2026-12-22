module

public import RareExperimentTriangle
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
namespace RareSequenceComparison
open RareExperimentTriangle

theorem eventually_of_seq {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {p : α → Prop} (h : ∀ a : ℕ → α, Tendsto a atTop l → ∀ᶠ j in atTop, p (a j)) :
    ∀ᶠ a in l, p a := by
  exact eventually_iff_seq_eventually.2 h

def compare {Θ X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Θ → Measure X) (Q : Θ → Measure Y) (B : Set Θ) (ε : ℝ) : Prop :=
  ∃ F : Kernel X Y, ∃ G : Kernel Y X, IsMarkovKernel F ∧ IsMarkovKernel G ∧
    ∀ t ∈ B, eventBound (F ∘ₘ P t) (Q t) ε ∧ eventBound (G ∘ₘ Q t) (P t) ε

theorem compare_triangle {Θ X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (P : Θ → Measure X) (Q : Θ → Measure Y) (R : Θ → Measure Z) (B : Set Θ)
    (hP : ∀ t ∈ B, IsProbabilityMeasure (P t))
    (hQ : ∀ t ∈ B, IsProbabilityMeasure (Q t))
    (hR : ∀ t ∈ B, IsProbabilityMeasure (R t))
    {ε δ : ℝ} (h₁ : compare P Q B ε) (h₂ : compare Q R B δ) :
    compare P R B (ε+δ) := by
  obtain ⟨F,G,hF,hG,hFG⟩ := h₁
  obtain ⟨U,V,hU,hV,hUV⟩ := h₂
  refine ⟨U ∘ₖ F,G ∘ₖ V,inferInstance,inferInstance,fun t ht => ?_⟩
  have := hP t ht
  have := hQ t ht
  have := hR t ht
  exact ⟨chain_bound F U _ _ _ (hFG t ht).1 (hUV t ht).1,
    add_comm δ ε ▸ chain_bound V G _ _ _ (hUV t ht).2 (hFG t ht).2⟩

end RareSequenceComparison
