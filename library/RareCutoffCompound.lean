module

public import RarePoissonCountWeight
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareCutoffCompound
noncomputable section

abbrev CountMarks (E : Type*) := Σ n : ℕ, Fin n → E


theorem measurable_tag {E : Type*} [MeasurableSpace E] (n : ℕ) :
    Measurable (fun w : Fin n → E => (⟨n,w⟩ : CountMarks E)) := by
  rw [measurable_iff_le_map]
  exact iInf_le _ n

private theorem measurable_branches {E T : Type*} [MeasurableSpace E] [MeasurableSpace T]
    (f : CountMarks E → T)
    (hf : ∀ n, Measurable (fun w : Fin n → E => f ⟨n,w⟩)) : Measurable f := by
  intro s hs
  change MeasurableSet[⨅ n : ℕ, MeasurableSpace.map (Sigma.mk n) inferInstance] (f ⁻¹' s)
  rw [MeasurableSpace.measurableSet_iInf]
  exact fun n => hf n hs

def weight (r : ℝ) (n : ℕ) : ℝ := Real.exp (-r)*r^n/(n.factorial:ℝ)

theorem weight_hasSum (r : ℝ) : HasSum (weight r) 1 := by
  change HasSum (fun n : ℕ => Real.exp (-r)*r^n/(n.factorial:ℝ)) 1
  simpa only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, one_pow, mul_one] using
    RarePoissonCountWeight.normalized_count_moment r 1

def tapeLaw {E : Type*} [MeasurableSpace E] (r : ℝ) (μ : Measure E) :
    Measure (CountMarks E) :=
  Measure.sum fun n => ENNReal.ofReal (weight r n) •
    (Measure.pi (fun _ : Fin n => μ)).map (fun w => ⟨n,w⟩)

theorem tapeLaw_probability {E : Type*} [MeasurableSpace E]
    (r : ℝ) (hr : 0 ≤ r) (μ : Measure E) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (tapeLaw r μ) := by
  constructor
  rw [tapeLaw,Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [smul_apply,Measure.map_apply (measurable_tag _) MeasurableSet.univ,
    preimage_univ, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => show 0 ≤ weight r n by unfold weight; positivity) (weight_hasSum r).summable,
    (weight_hasSum r).tsum_eq, ENNReal.ofReal_one]

theorem sum_marks_measurable {E : Type*} [MeasurableSpace E] (b : ℝ) (F : E → ℝ)
    (hF : Measurable F) :
    Measurable (fun w : CountMarks E => b + ∑ i : Fin w.1, F (w.2 i)) := by
  apply measurable_branches
  intro n
  change Measurable (fun w : Fin n → E => b + ∑ i : Fin n, F (w i))
  exact measurable_const.add (Finset.measurable_sum (Finset.univ : Finset (Fin n)) (fun i _ => hF.comp (measurable_pi_apply i)))

def law {E : Type*} [MeasurableSpace E] (r b : ℝ) (μ : Measure E) (F : E → ℝ) : Measure ℝ :=
  (tapeLaw r μ).map (fun w => b + ∑ i : Fin w.1, F (w.2 i))

theorem law_probability {E : Type*} [MeasurableSpace E] (r b : ℝ) (hr : 0 ≤ r)
    (μ : Measure E) [IsProbabilityMeasure μ] (F : E → ℝ) (hF : Measurable F) :
    IsProbabilityMeasure (law r b μ F) := by
  have := tapeLaw_probability r hr μ
  constructor
  rw [law, Measure.map_apply (sum_marks_measurable b F hF) MeasurableSet.univ, preimage_univ,measure_univ]

end
end RareCutoffCompound
