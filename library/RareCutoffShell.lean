module

public import RareCutoffCharacteristic
public import RareCutoffLevyMeasure

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareCutoffCompound
noncomputable section

open Complex in
theorem normalized_charFun {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    (hν : ν univ ≠ 0) (F : E → ℝ) (mF : Measurable F) (s b : ℝ) :
    charFun (law (ν.real univ) b (normalization ν) F) s =
      exp ((s*b:ℝ)*I + ∫ x, exp ((s*F x:ℝ)*I)-1 ∂ν) := by
  have := normalization_probability ν hν
  let J := fun x : E => exp ((s*F x:ℝ)*I)
  have hjm : Measurable J := by dsimp [J]; fun_prop
  have hji : Integrable J ν := Integrable.of_bound hjm.aestronglyMeasurable 1
    (ae_of_all _ fun x => by dsimp [J]; rw [norm_exp_ofReal_mul_I])
  have hpos : 0 < ν.real univ := ENNReal.toReal_pos hν (measure_ne_top _ _)
  rw [charFun_law (ν.real univ) b ENNReal.toReal_nonneg (normalization ν) F mF s]
  change exp ((s*b:ℝ)*I + (ν.real univ:ℂ)*((∫ x, J x ∂normalization ν)-1)) = _
  rw [normalization,integral_smul_measure,ENNReal.toReal_inv,Complex.real_smul,
    integral_sub hji (integrable_const _),integral_const,Complex.real_smul,mul_one]
  change exp ((s*b:ℝ)*I + ↑(ν.real univ)*(↑((ν.real univ)⁻¹)*(∫ x, J x ∂ν)-1)) =
    exp ((s*b:ℝ)*I + ((∫ x, J x ∂ν) - ↑(ν.real univ)))
  rw [ofReal_inv]
  congr 1
  field_simp [(ofReal_ne_zero.mpr hpos.ne')]

theorem cutoff_linear_integrable {κ R δ : ℝ} (hκ : 1 < κ) (hδ : 0 < δ) :
    Integrable (fun x : ℝ => x) (levyCut κ R δ) := by
  unfold levyCut RarePoissonIntensity.intensity
  rw [restrict_withDensity measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    show Ioi δ ∩ Ioi (0:ℝ) = Ioi δ from inter_eq_left.mpr (Ioi_subset_Ioi hδ.le)]
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop :
    Measurable (fun x : ℝ => ENNReal.ofReal (R*x^(-1-κ)))) (by simp)]
  have hi : IntegrableOn (fun x : ℝ => (max 0 R)*x^(-κ)) (Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -κ < -1) hδ).const_mul _
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hδ.trans hx
  rw [ENNReal.ofReal_mul' (Real.rpow_nonneg hx0.le _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hx0.le _),ENNReal.toReal_ofReal']
  rw [show -κ=(-1-κ)+1 by ring,Real.rpow_add hx0,Real.rpow_one]
  rw [max_comm 0 R,smul_eq_mul,mul_assoc]

open Complex in
/-- The literal cutoff observation has the compensated Lévy exponent, with no
separation of divergent terms at δ=0. -/
theorem levyLogLaw_charFun {κ R h δ : ℝ} (hκ : 1 < κ) (hR : 0 < R) (hδ : 0 < δ) (s : ℝ) :
    charFun (levyLogLaw κ R h δ) s =
      exp (∫ x, exp ((s*Real.log (1+h*x):ℝ)*I)-1-((s*h*x:ℝ)*I) ∂levyCut κ R δ) := by
  let ν := levyCut κ R δ
  have : IsFiniteMeasure ν := levyCut_finite (by linarith : 0 < κ) hR.le hδ
  have hn : ν univ ≠ 0 := levyCut_nonzero (by linarith : 0 < κ) hR hδ
  let F := fun x : ℝ => Real.log (1+h*x)
  let J := fun x : ℝ => exp ((s*F x:ℝ)*I)
  have mF : Measurable F := by dsimp [F]; fun_prop
  have mJ : Measurable J := by dsimp [J]; fun_prop
  have hJi : Integrable J ν := Integrable.of_bound mJ.aestronglyMeasurable 1
    (ae_of_all _ fun x => by dsimp [J]; rw [norm_exp_ofReal_mul_I])
  have hxi : Integrable (fun x : ℝ => x) ν := cutoff_linear_integrable hκ hδ
  have hsi : Integrable (fun x : ℝ => ((s*h*x:ℝ):ℂ)*I) ν :=
    ((hxi.const_mul (s*h)).ofReal).mul_const _
  unfold levyLogLaw
  dsimp only
  rw [normalized_charFun ν hn F mF]
  congr 1
  change ((s * -(∫ x, h*x ∂ν):ℝ):ℂ)*I+(∫ x, J x-1 ∂ν) =
    ∫ x, J x-1-((s*h*x:ℝ):ℂ)*I ∂ν
  have hJ1 : Integrable (fun x => J x - 1) ν := hJi.sub (integrable_const _)
  have hCast : (∫ x : ℝ, ((s*h*x:ℝ):ℂ) ∂ν) = Complex.ofReal (∫ x : ℝ, (s*h*x:ℝ) ∂ν) :=
    integral_complex_ofReal (μ := ν) (f := fun x => s*h*x)
  rw [integral_sub hJ1 hsi, integral_mul_const, hCast, integral_const_mul,integral_const_mul]
  simp only [Complex.ofReal_mul,Complex.ofReal_neg]
  ring

end
end RareCutoffCompound
