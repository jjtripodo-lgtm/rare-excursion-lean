module

public import RareCutoffLevyMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareCutoffCompound
noncomputable section

variable {E : Type*} [MeasurableSpace E]

/-- Literal integer-valued random point measure of the count-and-marks tape. -/
def pointMeasure (w : CountMarks E) : Measure E :=
  ∑ i : Fin w.1, Measure.dirac (w.2 i)

theorem pointMeasure_apply (w : CountMarks E) {s : Set E} (hs : MeasurableSet s) :
    pointMeasure w s = ∑ i : Fin w.1, s.indicator (fun _ => (1 : ℝ≥0∞)) (w.2 i) := by
  unfold pointMeasure
  classical
  induction (Finset.univ : Finset (Fin w.1)) using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih,
      Measure.dirac_apply' _ hs]
    rfl

theorem measurable_pointMeasure : Measurable (pointMeasure : CountMarks E → Measure E) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs t ht
  change MeasurableSet[⨅ n : ℕ, MeasurableSpace.map (Sigma.mk n) inferInstance] _
  rw [MeasurableSpace.measurableSet_iInf]
  intro n
  change MeasurableSet ((fun w : Fin n → E => pointMeasure ⟨n,w⟩ s) ⁻¹' t)
  have h : Measurable (fun w : Fin n → E => pointMeasure ⟨n,w⟩ s) := by
    simp only [pointMeasure_apply _ hs]
    exact Finset.measurable_sum (Finset.univ : Finset (Fin n)) (fun i _ =>
      ((measurable_const : Measurable (fun _ : E => (1 : ℝ≥0∞))).indicator hs).comp (measurable_pi_apply i))
  exact h ht

set_option maxHeartbeats 550000 in
/-- The exact Laplace functional of the marked tape, for every measurable
nonnegative mark test, without any simple-function approximation. -/
theorem laplace_tape (r : ℝ) (hr : 0 ≤ r) (μ : Measure E) [IsProbabilityMeasure μ]
    (f : E → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    (∫ w : CountMarks E, Real.exp (-∑ i : Fin w.1, f (w.2 i)) ∂tapeLaw r μ) =
      Real.exp (r*((∫ x, Real.exp (-f x) ∂μ)-1)) := by
  let J := fun x : E => Real.exp (-f x)
  let C := ∫ x, J x ∂μ
  let G := fun w : CountMarks E => Real.exp (-∑ i : Fin w.1, f (w.2 i))
  have mG : Measurable G := by
    have h := sum_marks_measurable 0 f hf
    simp only [zero_add] at h
    exact h.neg.exp
  have := tapeLaw_probability r hr μ
  have hi : Integrable G (tapeLaw r μ) := Integrable.of_bound
    mG.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [show G x = Real.exp (-∑ i : Fin x.1, f (x.2 i)) from rfl,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ => hf0 (x.2 i)))
  have hseries : HasSum (fun n => weight r n * C^n) (Real.exp (r*(C-1))) := by
    have h := (RarePoissonCountWeight.normalized_count_moment r C).mul_left (Real.exp (r*(C-1)))
    convert h using 1
    · funext n
      rw [mul_assoc, ← mul_assoc (Real.exp (r*(C-1))), ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul]
      rfl
    · rw [mul_one]
  change (∫ w, G w ∂tapeLaw r μ) = Real.exp (r*(C-1))
  rw [tapeLaw,integral_sum_measure hi, ← hseries.tsum_eq]
  apply tsum_congr
  intro n
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by unfold weight; positivity),
    integral_map (measurable_tag n).aemeasurable mG.aestronglyMeasurable]
  have he (w : Fin n → E) : G ⟨n,w⟩ = ∏ i : Fin n, J (w i) := by
    change Real.exp (-∑ i : Fin n, f (w i)) = _
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
  simp_rw [he]
  rw [integral_fintype_prod_eq_pow, Fintype.card_fin]
  rfl

theorem pointMeasure_integral (w : CountMarks E) (f : E → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂pointMeasure w) = ∑ i : Fin w.1, f (w.2 i) := by
  unfold pointMeasure
  rw [integral_finsetSum_measure (fun i _ =>
    integrable_dirac' (a := w.2 i) hf.stronglyMeasurable (by simp))]
  apply Finset.sum_congr rfl
  intro i hi
  exact integral_dirac' f (w.2 i) hf.stronglyMeasurable

theorem pointMeasure_laplace (r : ℝ) (hr : 0 ≤ r) (μ : Measure E) [IsProbabilityMeasure μ]
    (f : E → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    (∫ w : CountMarks E, Real.exp (-(∫ x, f x ∂pointMeasure w)) ∂tapeLaw r μ) =
      Real.exp (r*((∫ x, Real.exp (-f x) ∂μ)-1)) := by
  simp_rw [pointMeasure_integral _ f hf]
  exact laplace_tape r hr μ f hf hf0

theorem pointMeasure_normalized_intensity_laplace (ν : Measure E) [IsFiniteMeasure ν]
    (hn : ν univ ≠ 0) (f : E → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    (∫ w : CountMarks E, Real.exp (-(∫ x, f x ∂pointMeasure w))
      ∂tapeLaw (ν.real univ) (normalization ν)) =
      Real.exp (∫ x, (Real.exp (-f x) - 1) ∂ν) := by
  have := normalization_probability ν hn
  rw [pointMeasure_laplace (ν.real univ) ENNReal.toReal_nonneg (normalization ν) f hf hf0]
  congr 1
  have hm : ν.real univ ≠ 0 := by
    simp only [measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨hn, measure_ne_top ν univ⟩
  have hi : Integrable (fun x => Real.exp (-f x)) ν :=
    Integrable.of_bound hf.neg.exp.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (hf0 x))
  rw [normalization, integral_smul_measure, ENNReal.toReal_inv,
    integral_sub hi (integrable_const 1), integral_const]
  simp only [← measureReal_def, smul_eq_mul, mul_one]
  field_simp

theorem levyCut_pointMeasure_laplace {κ R δ : ℝ} (hk : 0 < κ) (hR : 0 < R)
    (hδ : 0 < δ) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    let ν := levyCut κ R δ
    (∫ w : CountMarks ℝ, Real.exp (-(∫ x, f x ∂pointMeasure w))
      ∂tapeLaw (ν.real univ) (normalization ν)) =
      Real.exp (∫ x, (Real.exp (-f x) - 1) ∂ν) := by
  have := levyCut_finite hk hR.le hδ
  exact pointMeasure_normalized_intensity_laplace _ (levyCut_nonzero hk hR hδ) f hf hf0

end
end RareCutoffCompound
