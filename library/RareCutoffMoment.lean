module

public import RareCutoffCompound

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareCutoffCompound
noncomputable section

/-- Actual moment of the cutoff law, with the finite mark moment as the only
integrability input. This is not merely formal normalization of a series. -/
theorem law_exp_moment {E : Type*} [MeasurableSpace E] (r b : ℝ) (hr : 0 ≤ r)
    (μ : Measure E) [IsProbabilityMeasure μ] (F : E → ℝ) (mF : Measurable F) (p : ℝ)
    (hi : Integrable (fun x => Real.exp (p*F x)) μ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (p*x)) ∂law r b μ F) =
      ENNReal.ofReal (Real.exp (p*b+r*((∫ x, Real.exp (p*F x) ∂μ)-1))) := by
  let H := fun w : CountMarks E => b + ∑ i : Fin w.1, F (w.2 i)
  let G := fun x : ℝ => Real.exp (p*x)
  let J := fun x : E => Real.exp (p*F x)
  let M := ∫ x, J x ∂μ
  have hG : Measurable G := by dsimp [G]; fun_prop
  have hH : Measurable H := sum_marks_measurable b F mF
  have hJ (x : E) : 0 ≤ J x := Real.exp_nonneg _
  have hM : 0 ≤ M := integral_nonneg hJ
  have hS : HasSum (fun n : ℕ => weight r n*(Real.exp (p*b)*M^n))
      (Real.exp (p*b+r*(M-1))) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (r*M)).mul_left (Real.exp (p*b)*Real.exp (-r))
    rw [← Real.exp_eq_exp_ℝ] at h
    convert h using 1
    · funext n
      dsimp [weight]
      rw [mul_pow]
      ring
    · rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
  unfold law
  rw [lintegral_map hG.ennreal_ofReal hH]
  change (∫⁻ w, ENNReal.ofReal (G (H w)) ∂tapeLaw r μ) = _
  rw [tapeLaw,lintegral_sum_measure,← hS.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by unfold weight; positivity)
      (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hM _))) hS.summable]
  apply tsum_congr
  intro n
  have hGH : Measurable (fun w => ENNReal.ofReal (G (H w))) := (hG.comp hH).ennreal_ofReal
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_map hGH (measurable_tag n)]
  have he (w : Fin n → E) : G (H ⟨n,w⟩) = Real.exp (p*b)*∏ i : Fin n, J (w i) := by
    change Real.exp (p*(b+∑ i : Fin n, F (w i))) = _
    rw [mul_add,Real.exp_add,Finset.mul_sum,Real.exp_sum]
  simp_rw [he]
  have hI : Integrable (fun w : Fin n → E => ∏ i : Fin n, J (w i))
      (Measure.pi (fun _ : Fin n => μ)) :=
    Integrable.fintype_prod (fun _ : Fin n => hi)
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul _)
    (ae_of_all _ fun w => mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ => hJ (w i))),
    integral_const_mul,integral_fintype_prod_eq_pow,Fintype.card_fin,
    ENNReal.ofReal_mul (show 0 ≤ weight r n by unfold weight; positivity)]

end
end RareCutoffCompound
