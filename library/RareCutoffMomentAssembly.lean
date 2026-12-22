module

public import RareCutoffSecond

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace RareCutoffCompound
noncomputable section

theorem law_integral_nonnegative {E : Type*} [MeasurableSpace E] (r b : ℝ) (hr : 0 ≤ r)
    (μ : Measure E) [IsProbabilityMeasure μ] (F : E → ℝ) (mF : Measurable F) (G : ℝ → ℝ)
    (mG : Measurable G) (hG : ∀ x, 0 ≤ G x) {a : ℝ} (ha : 0 ≤ a)
    (hi : ∀ n, Integrable (fun w : Fin n → E => G (b+∑ i : Fin n, F (w i)))
      (Measure.pi (fun _ : Fin n => μ)))
    (hs : HasSum (fun n : ℕ => weight r n * (∫ w : Fin n → E, G (b+∑ i : Fin n, F (w i))
      ∂Measure.pi (fun _ : Fin n => μ))) a) :
    Integrable G (law r b μ F) ∧ (∫ x, G x ∂law r b μ F) = a := by
  let H := fun w : CountMarks E => b + ∑ i : Fin w.1, F (w.2 i)
  have hH : Measurable H := sum_marks_measurable b F mF
  have hGH : Measurable (fun w => ENNReal.ofReal (G (H w))) := (mG.comp hH).ennreal_ofReal
  have hL : (∫⁻ x, ENNReal.ofReal (G x) ∂law r b μ F) = ENNReal.ofReal a := by
    unfold law
    rw [lintegral_map mG.ennreal_ofReal hH]
    change (∫⁻ w, ENNReal.ofReal (G (H w)) ∂tapeLaw r μ) = _
    rw [tapeLaw,lintegral_sum_measure,← hs.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by unfold weight; positivity)
        (integral_nonneg (fun _ => hG _))) hs.summable]
    apply tsum_congr
    intro n
    rw [lintegral_smul_measure, smul_eq_mul,lintegral_map hGH (measurable_tag n)]
    change ENNReal.ofReal (weight r n) * (∫⁻ w : Fin n → E,
      ENNReal.ofReal (G (b+∑ i : Fin n, F (w i))) ∂Measure.pi (fun _ : Fin n => μ)) = _
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ fun _ => hG _),
      ENNReal.ofReal_mul (show 0 ≤ weight r n by unfold weight; positivity)]
  refine ⟨⟨mG.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hG)).2
    (hL ▸ ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hG) mG.aestronglyMeasurable,hL,
    ENNReal.toReal_ofReal ha]

theorem law_integral_signed {E : Type*} [MeasurableSpace E] (r b : ℝ) (hr : 0 ≤ r)
    (μ : Measure E) [IsProbabilityMeasure μ] (F : E → ℝ) (mF : Measurable F)
    (G : ℝ → ℝ) (mG : Measurable G) (hi : Integrable G (law r b μ F)) :
    (∫ x, G x ∂law r b μ F) =
      ∑' n : ℕ, weight r n * (∫ w : Fin n → E, G (b+∑ i : Fin n, F (w i))
        ∂Measure.pi (fun _ : Fin n => μ)) := by
  let H := fun w : CountMarks E => b + ∑ i : Fin w.1, F (w.2 i)
  have hH : Measurable H := sum_marks_measurable b F mF
  have hI : Integrable (G ∘ H) (tapeLaw r μ) :=
    (integrable_map_measure mG.aestronglyMeasurable hH.aemeasurable).1 hi
  unfold law
  rw [integral_map hH.aemeasurable mG.aestronglyMeasurable]
  change (∫ x, (G ∘ H) x ∂tapeLaw r μ) = _
  rw [tapeLaw,integral_sum_measure hI]
  apply tsum_congr
  intro n
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by unfold weight; positivity),
    integral_map (measurable_tag n).aemeasurable (mG.comp hH).aestronglyMeasurable]
  rfl

/-- Exact first and second moments of the actual compensated finite-jump
observation. In particular its centered variance is intensity times the
second mark moment, not the mark variance. -/
theorem law_first_second {E : Type*} [MeasurableSpace E] (r b : ℝ) (hr : 0 ≤ r)
    (μ : Measure E) [IsProbabilityMeasure μ] (F : E → ℝ) (mF : Measurable F) (hf : MemLp F 2 μ) :
    let Q := law r b μ F
    let m := ∫ x, F x ∂μ
    let q := ∫ x, (F x)^2 ∂μ
    MemLp (fun x : ℝ => x) 2 Q ∧ (∫ x : ℝ, x ∂Q) = b+r*m ∧
      (∫ x : ℝ, x^2 ∂Q) = r*q+(b+r*m)^2 := by
  dsimp only
  let Q := law r b μ F
  let m := ∫ x, F x ∂μ
  let q := ∫ x, F x^2 ∂μ
  have : IsProbabilityMeasure Q := law_probability r b hr μ F mF
  have h2 (n : ℕ) := marks_first_second μ F hf n b
  have hS2 : HasSum (fun n : ℕ => weight r n * (∫ w : Fin n → E, (b+∑ i : Fin n, F (w i))^2
    ∂Measure.pi (fun _ : Fin n => μ))) (r*q+(b+r*m)^2) := by
    simp_rw [fun n => (h2 n).2.2]
    have ht := (((weight_first r).mul_right (q-m^2+2*b*m)).add
      ((weight_second r).mul_right (m^2))).add ((weight_hasSum r).mul_right (b^2))
    convert ht using 1
    · funext n
      dsimp [m,q]
      ring
    · ring
  have hP : 0 ≤ r*q+(b+r*m)^2 :=
    add_nonneg (mul_nonneg hr (integral_nonneg fun _ => sq_nonneg _)) (sq_nonneg _)
  have h2' := law_integral_nonnegative r b hr μ F mF (fun x => x^2) (by fun_prop)
    (fun _ => sq_nonneg _) hP (fun n => (h2 n).1.integrable_sq) hS2
  have hLp : MemLp (fun x : ℝ => x) 2 Q :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 h2'.1
  refine ⟨hLp,?_,h2'.2⟩
  rw [law_integral_signed r b hr μ F mF (fun x => x) measurable_id (hLp.integrable (by norm_num))]
  simp_rw [fun n => (h2 n).2.1]
  have hS1 : HasSum (fun n : ℕ => weight r n*(b+(n:ℝ)*m)) (b+r*m) := by
    convert ((weight_hasSum r).mul_right b).add ((weight_first r).mul_right m) using 1
    · funext n
      ring
    · ring
  exact hS1.tsum_eq

end
end RareCutoffCompound
