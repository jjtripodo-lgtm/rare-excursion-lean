module

public import RareCutoffMoment
public import RareCutoffShell
public import RareJumpMoment

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareCutoffCompound
noncomputable section

/-- At every positive cutoff, the actual likelihood power moment is the
exponential of its compensated Lévy power integral. -/
theorem cutoff_power_moment {κ R h δ p : ℝ} (hκ : 1 < κ) (hR : 0 < R) (hδ : 0 < δ)
    (hh : 0 ≤ h)
    (hp : Integrable (fun x : ℝ => (1+h*x)^p - 1 - p*h*x) (levyCut κ R δ)) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (p*x)) ∂levyLogLaw κ R h δ) =
      ENNReal.ofReal (Real.exp (∫ x, (1+h*x)^p-1-p*h*x ∂levyCut κ R δ)) := by
  let ν := levyCut κ R δ
  have : IsFiniteMeasure ν := levyCut_finite (by linarith : 0 < κ) hR.le hδ
  have hn : ν univ ≠ 0 := levyCut_nonzero (by linarith : 0 < κ) hR hδ
  have : IsProbabilityMeasure (normalization ν) := normalization_probability ν hn
  let F := fun x : ℝ => Real.log (1+h*x)
  let A := fun x : ℝ => (1+h*x)^p
  let M := ν.real univ
  have hm : 0 < M := ENNReal.toReal_pos hn (measure_ne_top _ _)
  have intX := cutoff_linear_integrable (R := R) hκ hδ
  have hLi : Integrable (fun x : ℝ => p*h*x) ν := intX.const_mul _
  have hAi : Integrable A ν := by
    apply ((hp.add hLi).add (integrable_const (1:ℝ))).congr
    exact ae_of_all _ fun x => by dsimp [A]; ring
  have hAe : (fun x => Real.exp (p*F x)) =ᵐ[ν] A := by
    filter_upwards [ae_restrict_mem (μ := RarePoissonIntensity.intensity κ R) measurableSet_Ioi] with x hx
    have hx' : 0 < x := hδ.trans hx
    have hx1 : 0 < 1+h*x := by positivity
    dsimp [A,F]
    rw [Real.rpow_def_of_pos hx1,mul_comm]
  have heI : Integrable (fun x => Real.exp (p*F x)) ν := hAi.congr hAe.symm
  have heN : Integrable (fun x => Real.exp (p*F x)) (normalization ν) := by
    apply heI.smul_measure
    exact ENNReal.inv_ne_top.mpr hn
  have hF : Measurable F := by dsimp [F]; fun_prop
  change (∫⁻ x, ENNReal.ofReal (Real.exp (p*x)) ∂law M (-(∫ x, h*x ∂ν)) (normalization ν) F) = _
  rw [law_exp_moment M _ hm.le (normalization ν) F hF p heN]
  congr 2
  have hD : (∫ x, A x-1-p*h*x ∂ν) =
    (∫ x, A x ∂ν)-M-(∫ x, p*h*x ∂ν) := by
    have hiA : Integrable (fun x => A x-1) ν := hAi.sub (integrable_const _)
    rw [integral_sub hiA hLi,integral_sub hAi (integrable_const _),
      integral_const,smul_eq_mul,mul_one]
  change p*(-∫ x, h*x ∂ν)+M*((∫ x, Real.exp (p*F x) ∂normalization ν)-1) =
    ∫ x, A x-1-p*h*x ∂ν
  rw [normalization,integral_smul_measure,integral_congr_ae hAe,ENNReal.toReal_inv,smul_eq_mul,
    hD,integral_const_mul,integral_const_mul]
  change p*(-(h*(∫ x, x ∂ν)))+M*(M⁻¹*(∫ x, A x ∂ν)-1) =
    (∫ x,A x ∂ν)-M-(p*h)*(∫ x,x ∂ν)
  field_simp [hm.ne']
  ring

/-- Actual cutoff experiment is normalized at likelihood power one. -/
theorem cutoff_likelihood_mean_one {κ R h δ : ℝ} (hκ : 1 < κ) (hR : 0 < R) (hδ : 0 < δ)
    (hh : 0 ≤ h) :
    (∫⁻ x, ENNReal.ofReal (Real.exp x) ∂levyLogLaw κ R h δ) = 1 := by
  have hz : ∀ x : ℝ, (1+h*x)^(1:ℝ)-1-h*x = 0 := by
    intro x
    rw [Real.rpow_one]
    ring
  have hi : Integrable (fun x : ℝ => (1+h*x)^(1:ℝ)-1-1*h*x) (levyCut κ R δ) := by
    simp_rw [one_mul,hz]
    exact integrable_zero _ _ _

  simpa only [hz,integral_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul] using
    cutoff_power_moment hκ hR hδ hh hi

theorem cutoff_likelihood_power {κ R h δ p : ℝ} (hκ : 1 < κ) (hκ2 : κ < 2)
    (hR : 0 < R) (hδ : 0 < δ) (hh : 0 ≤ h) (hp : 1 < p) (hpκ : p < κ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (p*x)) ∂levyLogLaw κ R h δ) =
      ENNReal.ofReal (Real.exp (∫ x, (1+h*x)^p-1-p*h*x ∂levyCut κ R δ)) :=
  cutoff_power_moment hκ hR hδ hh
    ((RareJumpMoment.power_compensation_integrable hp hpκ hκ2 hR.le hh).restrict)

end
end RareCutoffCompound
