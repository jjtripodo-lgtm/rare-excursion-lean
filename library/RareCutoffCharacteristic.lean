module

public import RareCutoffCompound

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareCutoffCompound
noncomputable section
set_option maxHeartbeats 850000 in
open Complex in
theorem charFun_law {E : Type*} [MeasurableSpace E] (r b : ℝ) (hr : 0 ≤ r)
    (μ : Measure E) [IsProbabilityMeasure μ] (F : E → ℝ) (hF : Measurable F) (s : ℝ) :
    charFun (law r b μ F) s =
      exp ((s*b:ℝ)*I + r*((∫ x, exp ((s*F x:ℝ)*I) ∂μ)-1)) := by
  let J := fun x : E => exp ((s*F x:ℝ)*I)
  let C := ∫ x, J x ∂μ
  let G := fun x : ℝ => exp ((s*x:ℝ)*I)
  let H := fun w : CountMarks E => b + ∑ i : Fin w.1, F (w.2 i)
  have mG : Measurable G := by dsimp [G]; fun_prop
  have mH : Measurable H := sum_marks_measurable b F hF
  have := tapeLaw_probability r hr μ
  have hi : Integrable (G ∘ H) (tapeLaw r μ) := Integrable.of_bound
    (mG.comp mH).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      change ‖exp ((s*H x:ℝ)*I)‖ ≤ 1
      rw [norm_exp_ofReal_mul_I])
  have hseries :
      HasSum (fun n : ℕ => (weight r n : ℂ) * (exp ((s*b:ℝ)*I) * C^n))
        (exp ((s*b:ℝ)*I + r*(C-1))) := by
    have ht := (NormedSpace.expSeries_div_hasSum_exp ((r:ℂ)*C)).mul_left
      (exp ((s*b:ℝ)*I) * exp (-(r:ℂ)))
    rw [← exp_eq_exp_ℂ] at ht
    convert ht using 1
    · funext n
      simp only [weight, ofReal_div, ofReal_mul, ofReal_pow, ofReal_natCast, ofReal_exp, ofReal_neg]
      rw [mul_pow]
      ring
    · rw [← exp_add,← exp_add]
      congr 1
      ring
  rw [charFun_apply_real]
  simp only [← Complex.ofReal_mul]
  change (∫ x, G x ∂(tapeLaw r μ).map H) = _
  rw [integral_map mH.aemeasurable mG.aestronglyMeasurable]
  change (∫ x, (G ∘ H) x ∂tapeLaw r μ) = _
  rw [tapeLaw,integral_sum_measure hi]
  rw [← hseries.tsum_eq]
  apply tsum_congr
  intro n
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by unfold weight; positivity),
    integral_map (measurable_tag n).aemeasurable (mG.comp mH).aestronglyMeasurable]
  have he (w : Fin n → E) :
      (G ∘ H) ⟨n,w⟩ = exp ((s*b:ℝ)*I) * ∏ i : Fin n, J (w i) := by
    change exp ((s*(b+∑ i : Fin n, F (w i)):ℝ)*I) = _
    rw [mul_add, ofReal_add, add_mul, exp_add]
    congr 1
    rw [← exp_sum]
    push_cast
    rw [Finset.mul_sum,Finset.sum_mul]
  simp_rw [he]
  rw [integral_const_mul,integral_fintype_prod_eq_pow, Fintype.card_fin]
  rfl

end
end RareCutoffCompound
