module

public import RareNullOriginalWord
public import RareRawExtremeRisk
public import RareCompareRiskLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory Topology
namespace RarePhysicalFamilyApprox
open RareRandomizedRiskTransfer RareRawRN RareRawPathLaw RareWordCoordinates

theorem minimax_measurableEquiv {X Y Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty Θ] (e : X ≃ᵐ Y)
    (Q : Measure X) (P : Θ → Measure X) [IsProbabilityMeasure Q] [∀ t, IsProbabilityMeasure (P t)] :
    value Q P = value (Q.map e) (fun t => (P t).map e) := by
  let K := Kernel.deterministic e e.measurable
  let J := Kernel.deterministic e.symm e.symm.measurable
  have hK : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _))
  have hJ : IsMarkovKernel J := inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _))
  let : IsProbabilityMeasure (Q.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
  let : ∀ t, IsProbabilityMeasure ((P t).map e) := fun _ =>
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
  have hforward (μ : Measure X) : K ∘ₘ μ = μ.map e := Measure.deterministic_comp_eq_map e.measurable
  have hback (μ : Measure X) : J ∘ₘ (μ.map e) = μ := by
    change Kernel.deterministic _ e.symm.measurable ∘ₘ (μ.map e) = μ
    rw [Measure.deterministic_comp_eq_map e.symm.measurable,
      Measure.map_map e.symm.measurable e.measurable]
    simp
  have he := value_abs_le_of_kernels K J Q P (Q.map e) (fun t => (P t).map e)
    (ε := 0) (δ := 0)
    (fun s _ => by rw [hforward]; simp)
    (fun t s _ => by rw [hforward]; simp)
    (fun s _ => by rw [hback]; simp)
    (fun t s _ => by rw [hback]; simp)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by simpa only [add_zero] using he) (abs_nonneg _)))

theorem original_prefix_risk_coordinate {Y Θ : Type*} [MeasurableSpace Y] [Nonempty Θ]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (q a : ℝ) (n : ℕ) (h : Θ → ℝ) (hq : 0≤q) (hq1 : q<1)
    (ha : ∀ t, 0 ≤ h t*a ∧ h t*a ≤ 1) :
    value (nullWord μ n)
      (fun t => observedWord (transition (h t*a) q) μ ν (stationary (h t*a) q) n) =
    value (Measure.pi (fun _ : Fin n => μ))
      (fun t => originalObservationLaw μ ν q a n (h t)) := by
  let := null_probability μ n
  let : ∀ t, IsProbabilityMeasure
      (observedWord (transition (h t*a) q) μ ν (stationary (h t*a) q) n) :=
    fun t => geometric_hmm_probability _ _ _ _ (ha t).1 (ha t).2 hq hq1 n
  have hh := minimax_measurableEquiv (wordEquiv n) (nullWord μ n)
    (fun t => observedWord (transition (h t*a) q) μ ν (stationary (h t*a) q) n)
  rw [(nullCoordinates μ n).map_eq] at hh
  exact hh

end RarePhysicalFamilyApprox
