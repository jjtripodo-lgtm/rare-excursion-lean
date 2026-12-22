module

public import RareCutoffPointLaplace
public import RareCutoffShell

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareCutoffCompound
noncomputable section
variable {E : Type*} [MeasurableSpace E]
set_option maxHeartbeats 550000 in
theorem exponential_tape (r : ℝ) (hr : 0 ≤ r) (μ : Measure E) [IsProbabilityMeasure μ]
    (f : E → ℝ) (hf : Measurable f) (hif : Integrable (fun x => Real.exp (f x)) μ) :
    (∫ w : CountMarks E, Real.exp (∑ i : Fin w.1, f (w.2 i)) ∂tapeLaw r μ) =
      Real.exp (r*((∫ x, Real.exp (f x) ∂μ)-1)) := by
  let J := fun x : E => Real.exp (f x)
  let C := ∫ x, J x ∂μ
  let G := fun w : CountMarks E => Real.exp (∑ i : Fin w.1, f (w.2 i))
  have mG : Measurable G := by
    have h := sum_marks_measurable 0 f hf
    simp only [zero_add] at h
    exact h.exp
  have hseries : HasSum (fun n => weight r n * C^n) (Real.exp (r*(C-1))) := by
    have h := (RarePoissonCountWeight.normalized_count_moment r C).mul_left (Real.exp (r*(C-1)))
    convert h using 1
    · funext n
      rw [mul_assoc, ← mul_assoc (Real.exp (r*(C-1))), ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul]
      rfl
    · rw [mul_one]
  let Q (n : ℕ) := ENNReal.ofReal (weight r n) •
    (Measure.pi (fun _ : Fin n => μ)).map (fun w => (⟨n,w⟩ : CountMarks E))
  have he (n : ℕ) (w : Fin n → E) : G ⟨n,w⟩ = ∏ i : Fin n, J (w i) := by
    change Real.exp (∑ i : Fin n, f (w i)) = _
    rw [Real.exp_sum]
  have hQ (n : ℕ) : Integrable G (Q n) := by
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    rw [integrable_map_measure mG.aestronglyMeasurable (measurable_tag n).aemeasurable]
    change Integrable (fun w : Fin n → E => G ⟨n,w⟩) (Measure.pi fun _ => μ)
    simp_rw [he]
    exact Integrable.fintype_prod (fun _ : Fin n => hif)
  have hval (n : ℕ) : ∫ w, G w ∂Q n = weight r n * C^n := by
    unfold Q
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by unfold weight; positivity),
      integral_map (measurable_tag n).aemeasurable mG.aestronglyMeasurable]
    simp_rw [he]
    rw [integral_fintype_prod_eq_pow, Fintype.card_fin]
    rfl
  have hnorm : ∀ w, ‖G w‖ = G w := fun w => Real.norm_of_nonneg (Real.exp_pos _).le
  have hi : Integrable G (tapeLaw r μ) := by
    apply integrable_sum_measure hQ
    simp_rw [hnorm,hval]
    exact hseries.summable
  change (∫ w, G w ∂tapeLaw r μ) = Real.exp (r*(C-1))
  rw [tapeLaw,integral_sum_measure hi, ← hseries.tsum_eq]
  exact tsum_congr hval

theorem normalized_exponential_tape (ν : Measure E) [IsFiniteMeasure ν]
    (hn : ν univ ≠ 0) (f : E → ℝ) (hf : Measurable f)
    (hi : Integrable (fun x => Real.exp (f x)) ν) :
    (∫ w : CountMarks E, Real.exp (∑ i : Fin w.1, f (w.2 i))
      ∂tapeLaw (ν.real univ) (normalization ν)) =
      Real.exp (∫ x, (Real.exp (f x) - 1) ∂ν) := by
  have := normalization_probability ν hn
  rw [exponential_tape (ν.real univ) ENNReal.toReal_nonneg (normalization ν) f hf
    (hi.smul_measure (ENNReal.inv_ne_top.mpr hn))]
  congr 1
  have hm : ν.real univ ≠ 0 := by
    simp only [measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨hn, measure_ne_top ν univ⟩
  rw [normalization, integral_smul_measure, ENNReal.toReal_inv,
    integral_sub hi (integrable_const 1), integral_const]
  simp only [← measureReal_def, smul_eq_mul, mul_one]
  field_simp

/-- Change of intensity at the level of the exact point-process Laplace
functional, including the likelihood normalizer (take f=0). -/
theorem cutoff_tilt_laplace {κ R δ h : ℝ} (hk : 1 < κ) (hR : 0 < R)
    (hδ : 0 < δ) (hh : 0 ≤ h) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    let ν := levyCut κ R δ
    let νh := ν.withDensity (fun x => ENNReal.ofReal (1+h*x))
    (∫ w : CountMarks ℝ, Real.exp ((∑ i : Fin w.1, Real.log (1+h*w.2 i)) -
      (∫ x, h*x ∂ν) - (∫ x, f x ∂pointMeasure w))
      ∂tapeLaw (ν.real univ) (normalization ν)) =
      Real.exp (∫ x, (Real.exp (-f x) - 1) ∂νh) := by
  let ν := levyCut κ R δ
  let νh := ν.withDensity (fun x => ENNReal.ofReal (1+h*x))
  let g := fun x : ℝ => Real.log (1+h*x) - f x
  let b := ∫ x, h*x ∂ν
  have := levyCut_finite (by linarith : 0 < κ) hR.le hδ
  have hn := levyCut_nonzero (by linarith : 0 < κ) hR hδ
  have hpos : ∀ᵐ x ∂ν, 0 < x := by
    filter_upwards [ae_restrict_mem (μ := RarePoissonIntensity.intensity κ R)
      (s := Ioi δ) measurableSet_Ioi] with x hx
    exact hδ.trans hx
  have hm : Measurable g := ((Real.measurable_log.comp
    ((measurable_const.mul measurable_id).const_add 1))).sub hf
  have hxI : Integrable (fun x : ℝ => h*x) ν :=
    (cutoff_linear_integrable (R := R) hk hδ).const_mul h
  have hA : Integrable (fun x : ℝ => 1+h*x) ν := (integrable_const 1).add hxI
  have heq : (fun x => Real.exp (g x)) =ᵐ[ν]
      fun x => (1+h*x)*Real.exp (-f x) := by
    filter_upwards [hpos] with x hx
    have hx' : 0 < 1+h*x := by positivity
    simp [g,sub_eq_add_neg,Real.exp_add, Real.exp_log hx']
  have hG : Integrable (fun x => Real.exp (g x)) ν := by
    refine hA.mono' hm.exp.aestronglyMeasurable ?_
    filter_upwards [hpos,heq] with x hx he
    rw [he,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x)))
  have ht (w : CountMarks ℝ) :
      Real.exp ((∑ i : Fin w.1, Real.log (1+h*w.2 i)) - b -
        (∫ x, f x ∂pointMeasure w)) =
      Real.exp (-b) * Real.exp (∑ i : Fin w.1, g (w.2 i)) := by
    rw [pointMeasure_integral _ f hf, ← Real.exp_add]
    congr 1
    simp only [g,Finset.sum_sub_distrib]
    ring
  change (∫ w : CountMarks ℝ, Real.exp ((∑ i : Fin w.1, Real.log (1+h*w.2 i)) - b -
        (∫ x, f x ∂pointMeasure w)) ∂tapeLaw (ν.real univ) (normalization ν)) =
    Real.exp (∫ x, (Real.exp (-f x)-1) ∂νh)
  simp_rw [ht]
  rw [integral_const_mul,normalized_exponential_tape ν hn g hm hG,← Real.exp_add]
  congr 1
  unfold νh
  have mW : Measurable (fun x : ℝ => ENNReal.ofReal (1+h*x)) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul mW (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [show -b + (∫ x, (Real.exp (g x) - 1) ∂ν) =
      ∫ x, (Real.exp (g x) - 1) - h*x ∂ν by
        rw [show (∫ x, Real.exp (g x) - 1 - h*x ∂ν) =
          (∫ x, Real.exp (g x) - 1 ∂ν) - (∫ x, h*x ∂ν) from
            integral_sub (hG.sub (integrable_const 1)) hxI]
        unfold b
        ring]
  apply integral_congr_ae
  filter_upwards [hpos,heq] with x hx he
  rw [he, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

theorem cutoff_tilted_mass {κ R δ h : ℝ} (hk : 1 < κ) (hR : 0 < R)
    (hδ : 0 < δ) (hh : 0 ≤ h) :
    let ν := levyCut κ R δ
    (ν.withDensity (fun x => ENNReal.ofReal (1+h*x))) univ =
      ENNReal.ofReal (ν.real univ + ∫ x, h*x ∂ν) := by
  let ν := levyCut κ R δ
  have := levyCut_finite (by linarith : 0 < κ) hR.le hδ
  have hp : ∀ᵐ x ∂ν, 0 < x := by
    filter_upwards [ae_restrict_mem (μ := RarePoissonIntensity.intensity κ R)
      (s := Ioi δ) measurableSet_Ioi] with x hx
    exact hδ.trans hx
  have hxI : Integrable (fun x : ℝ => h*x) ν :=
    (cutoff_linear_integrable (R := R) hk hδ).const_mul h
  have hA : Integrable (fun x : ℝ => 1+h*x) ν := (integrable_const 1).add hxI
  change (ν.withDensity (fun x => ENNReal.ofReal (1+h*x))) univ = _
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hA (hp.mono fun x hx => by positivity)]
  congr 1
  rw [show (∫ x, 1+h*x ∂ν) = (∫ _ : ℝ, (1:ℝ) ∂ν) + ∫ x, h*x ∂ν from
    integral_add (integrable_const 1) hxI, integral_const]
  simp [ν]

theorem cutoff_tilt_actual_laplace {κ R δ h : ℝ} (hk : 1 < κ) (hR : 0 < R)
    (hδ : 0 < δ) (hh : 0 ≤ h) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    let ν := levyCut κ R δ
    let νh := ν.withDensity (fun x => ENNReal.ofReal (1+h*x))
    (∫ w : CountMarks ℝ, Real.exp ((∑ i : Fin w.1, Real.log (1+h*w.2 i)) -
      (∫ x, h*x ∂ν) - (∫ x, f x ∂pointMeasure w))
      ∂tapeLaw (ν.real univ) (normalization ν)) =
    (∫ w : CountMarks ℝ, Real.exp (-(∫ x, f x ∂pointMeasure w))
      ∂tapeLaw (νh.real univ) (normalization νh)) := by
  let ν := levyCut κ R δ
  let νh := ν.withDensity (fun x => ENNReal.ofReal (1+h*x))
  have hmass : νh univ = ENNReal.ofReal (ν.real univ + ∫ x, h*x ∂ν) :=
    cutoff_tilted_mass hk hR hδ hh
  have iν := levyCut_finite (by linarith : 0 < κ) hR.le hδ
  have : IsFiniteMeasure νh := ⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩
  have hn : νh univ ≠ 0 := by
    rw [hmass]
    apply (ENNReal.ofReal_pos.mpr ?_).ne'
    have hbase : 0 < ν.real univ :=
      ENNReal.toReal_pos (levyCut_nonzero (by linarith : 0 < κ) hR hδ) (measure_ne_top _ _)
    have hI : 0 ≤ ∫ x, h*x ∂ν := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (μ := RarePoissonIntensity.intensity κ R)
        (s := Ioi δ) measurableSet_Ioi] with x hx
      exact mul_nonneg hh (hδ.trans hx).le
    linarith
  exact (cutoff_tilt_laplace hk hR hδ hh f hf hf0).trans
    (pointMeasure_normalized_intensity_laplace νh hn f hf hf0).symm

end
end RareCutoffCompound
