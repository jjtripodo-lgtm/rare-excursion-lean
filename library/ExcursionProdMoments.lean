module

public import ExcursionPrefixExistence
public import RareExcursionComposition

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace ExcursionNF

theorem prod_integral_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    {p : ℝ} (hp : 0 < p) (hpi : Integrable (fun x => (A 0 x)^p) μ)
    (n : ℕ) :
    let G := fun z => (RareExcursionComposition.prod (fun j => A j z) n)^p
    Integrable G μ ∧ (∫ x, G x ∂μ) = (∫ x, (A 0 x)^p ∂μ)^n := by
  let f : ℝ → ℝ := fun s => s^p
  have hf : Measurable f := (Real.continuous_rpow_const hp.le).measurable
  have hpiN (i : ℕ) : Integrable (fun x => (A i x)^p) μ := by
    apply (integrable_map_measure hf.aestronglyMeasurable (hA i).aemeasurable).1
    rw [hd i]
    exact (integrable_map_measure hf.aestronglyMeasurable (hA 0).aemeasurable).2 hpi
  have hmean (i : ℕ) : (∫ x, (A i x)^p ∂μ) = ∫ x, (A 0 x)^p ∂μ := by
    change (∫ x, f (A i x) ∂μ) = ∫ x, f (A 0 x) ∂μ
    rw [← integral_map (hA i).aemeasurable hf.aestronglyMeasurable, hd i,
      integral_map (hA 0).aemeasurable hf.aestronglyMeasurable]
  have hpN (x : Ω) (m : ℕ) : RareExcursionComposition.prod (fun j => A j x) m =
      ∏ j ∈ Finset.range m, A j x := by
    induction m with
    | zero => simp [RareExcursionComposition.prod]
    | succ m ih => rw [RareExcursionComposition.prod, ih, Finset.prod_range_succ, mul_comm]
  let r := ∫ x, (A 0 x)^p ∂μ
  have hr : 0 ≤ r := integral_nonneg fun x => Real.rpow_nonneg (ha 0 x) _
  have hl (i : ℕ) : (∫⁻ x, ENNReal.ofReal ((A i x)^p) ∂μ) = ENNReal.ofReal r := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hpiN i)
      (.of_forall fun x => Real.rpow_nonneg (ha i x) p),hmean i]
  have hGn : ∀ x, 0 ≤ (RareExcursionComposition.prod (fun j => A j x) n)^p :=
    fun x => Real.rpow_nonneg (RareExcursionComposition.prod_nonneg _ (fun j => ha j x) n) _
  have H := ExcursionPrefixAE.iid_prefix_moment μ A p hp.le hA ha hi (ENNReal.ofReal r) hl n
  simp_rw [← hpN] at H
  rw [← ENNReal.ofReal_pow hr] at H
  have hm : Measurable (fun x => (RareExcursionComposition.prod (fun j => A j x) n)^p) := by
    simp_rw [hpN]
    exact ((Finset.measurable_prod _ (fun j _ => hA j)).pow_const p)
  have hG : Integrable (fun x => (RareExcursionComposition.prod (fun j => A j x) n)^p) μ :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hGn)).2
      (H.symm ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨hG,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hG (.of_forall hGn)] at H
  have HT := congrArg ENNReal.toReal H
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hGn), ENNReal.toReal_ofReal (pow_nonneg hr n)] using HT


end ExcursionNF
