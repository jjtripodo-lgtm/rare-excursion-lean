module

public import RareExcursionComposition
public import ExcursionPrefixExistence
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace ExcursionMovingTail
open RareExcursionComposition

private theorem drive_sum_suffix (A : ℕ → ℝ) (n : ℕ) :
    drive A n = ∑ i ∈ Finset.range n, ∏ j ∈ Finset.Ico i n, A j := by
  induction n with
  | zero => simp [drive]
  | succ n ih =>
    rw [drive, ih, Finset.sum_range_succ]
    have hg : ∑ i ∈ Finset.range n, ∏ j ∈ Finset.Ico i (n+1), A j =
        (∑ i ∈ Finset.range n, ∏ j ∈ Finset.Ico i n, A j)*A n := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.prod_Ico_succ_top (Finset.mem_range.1 hi).le A
    rw [hg, Finset.prod_Ico_succ_top le_rfl]
    simp
    ring

private theorem finite_product_rpow_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Ω → ℝ) (κ : ℝ) (hk : 0 ≤ κ)
    (hm : ∀ j, Measurable (A j)) (hn : ∀ j x, 0 ≤ A j x)
    (hi : iIndepFun A μ) (hI : ∀ j, Integrable (fun x => (A j x)^κ) μ) (s : Finset ℕ) :
    Integrable (fun x => (∏ j ∈ s, A j x)^κ) μ := by
  let g : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (y^κ)
  have hg : Measurable g := (Real.continuous_rpow_const hk).measurable.ennreal_ofReal
  let V : ℕ → Ω → ℝ≥0∞ := fun j => g ∘ A j
  have hv : ∀ j, Measurable (V j) := fun j => hg.comp (hm j)
  have hiv : iIndepFun V μ := hi.comp (fun _ => g) (fun _ => hg)
  have hJ (j : ℕ) : (∫⁻ x, V j x ∂μ) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all μ (fun x => Real.rpow_nonneg (hn j x) κ))).mp (hI j).2
  refine ⟨((Finset.measurable_prod _ (fun j _ => hm j)).pow_const κ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ (fun x => Real.rpow_nonneg
    (Finset.prod_nonneg fun j _ => hn j x) κ))]
  have hc : (∫⁻ x, ENNReal.ofReal ((∏ j ∈ s, A j x)^κ) ∂μ) =
      ∫⁻ x, ∏ j ∈ s, V j x ∂μ := by
    apply lintegral_congr
    intro x
    rw [ExcursionFiniteTiltedMoment.prod_rpow_nonnegative _ _ (fun j _ => hn j x)]
    exact ENNReal.ofReal_prod_of_nonneg (fun j _ => Real.rpow_nonneg (hn j x) _)
  rw [hc, ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hiv hv]
  exact ENNReal.prod_lt_top fun j _ => hJ j

private theorem integrable_rpow_add_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (κ : ℝ) (hk : 0 ≤ κ) (hnf : ∀ x, 0 ≤ f x) (hng : ∀ x, 0 ≤ g x)
    (hfI : Integrable (fun x => (f x)^κ) μ) (hgI : Integrable (fun x => (g x)^κ) μ) :
    Integrable (fun x => (f x+g x)^κ) μ := by
  apply ((hfI.add hgI).const_mul (2^κ)).mono' ((hf.add hg).pow_const κ).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  change ‖(f x+g x)^κ‖ ≤ 2^κ * ((f x)^κ+(g x)^κ)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (add_nonneg (hnf x) (hng x)) _)]
  by_cases h : f x ≤ g x
  · calc
      _ ≤ (2*g x)^κ := Real.rpow_le_rpow (add_nonneg (hnf x) (hng x)) (by linarith) hk
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) (hng x)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg (hnf x) _))
          (Real.rpow_nonneg (by norm_num) _)
  · calc
      _ ≤ (2*f x)^κ := Real.rpow_le_rpow (add_nonneg (hnf x) (hng x)) (by linarith [le_of_not_ge h]) hk
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) (hnf x)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg (hng x) _))
          (Real.rpow_nonneg (by norm_num) _)

theorem independent_word_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (κ : ℝ) (hk : 0 < κ) (hm : ∀ j, Measurable (A j)) (hn : ∀ j x, 0 ≤ A j x)
    (hi : iIndepFun A μ) (hI : ∀ j, Integrable (fun x => (A j x)^κ) μ) (n : ℕ) :
    Integrable (fun a => (RareExcursionComposition.prod (fun j => A j a) n)^κ) μ ∧
    Integrable (fun a => (drive (fun j => A j a) n)^κ) μ := by
  constructor
  · have hp (a : Ω) (m : ℕ) : RareExcursionComposition.prod (fun j => A j a) m =
        ∏ j ∈ Finset.range m, A j a := by
      induction m with
      | zero => simp [RareExcursionComposition.prod]
      | succ m ih => rw [RareExcursionComposition.prod, ih, Finset.prod_range_succ, mul_comm]
    simpa only [hp] using finite_product_rpow_integrable μ A κ hk.le hm hn hi hI (Finset.range n)
  · simp_rw [drive_sum_suffix]
    let B : ℕ → Ω → ℝ := fun i x => ∏ j ∈ Finset.Ico i n, A j x
    have hs (s : Finset ℕ) : Integrable (fun x => (∑ i ∈ s, B i x)^κ) μ := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [Real.zero_rpow hk.ne']
      | insert i s hmem ih =>
        simp only [Finset.sum_insert hmem]
        exact integrable_rpow_add_of_nonneg μ _ _
          (Finset.measurable_prod _ (fun _ _ => hm _))
          (Finset.measurable_sum _ (fun _ _ => Finset.measurable_prod _ (fun _ _ => hm _)))
          κ hk.le
          (fun x => Finset.prod_nonneg (fun j _ => hn j x))
          (fun x => Finset.sum_nonneg fun _ _ => Finset.prod_nonneg (fun j _ => hn j x))
          (finite_product_rpow_integrable μ A κ hk.le hm hn hi hI (Finset.Ico i n)) ih
    exact hs (Finset.range n)
end ExcursionMovingTail
