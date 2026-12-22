module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.InformationTheory.KullbackLeibler.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace RareLimitingGaussian

noncomputable def weight (v : ℝ≥0) (h z : ℝ) : ℝ :=
  Real.exp (h*z-(v:ℝ)*h^2/2)

noncomputable def alternative (Q : Measure ℝ) (v : ℝ≥0) (h : ℝ) : Measure ℝ :=
  Q.withDensity (fun z => ENNReal.ofReal (weight v h z))

theorem exact_reverse_entropy (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (v : ℝ≥0) (h : ℝ)
    (hz : Integrable (fun z : ℝ => z) Q) (hz0 : (∫ z, z ∂Q) = 0)
    (hi₀ : Integrable (fun z => Real.exp (h*z)) Q)
    (hmExp : (∫ z, Real.exp (h*z) ∂Q) = Real.exp ((v:ℝ)*h^2/2)) :
    let P := alternative Q v h
    IsProbabilityMeasure P ∧
      (InformationTheory.klDiv Q P).toReal = (v:ℝ)*h^2/2 := by
  dsimp only
  let P := alternative Q v h
  let c := (v:ℝ)*h^2/2
  have hM : Measurable (weight v h) :=
    ((measurable_const.mul measurable_id).sub measurable_const).exp
  have hw (z : ℝ) : weight v h z = Real.exp (-c)*Real.exp (h*z) := by
    change Real.exp (h*z-c) = Real.exp (-c)*Real.exp (h*z)
    rw [← Real.exp_add,add_comm (-c),sub_eq_add_neg]
  have hi : Integrable (weight v h) Q := by
    rw [show weight v h = (fun z => Real.exp (-c)*Real.exp (h*z)) from funext hw]
    exact hi₀.const_mul _
  have hI : (∫ z, weight v h z ∂Q) = 1 := by
    simp_rw [hw]
    rw [integral_const_mul]
    rw [hmExp,← Real.exp_add]
    rw [show -c+(v:ℝ)*h^2/2 = 0 by dsimp [c]; ring, Real.exp_zero]
  have hp : IsProbabilityMeasure P := by
    constructor
    change Q.withDensity (fun z => ENNReal.ofReal (weight v h z)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (fun z => (Real.exp_pos _).le)), hI,
      ENNReal.ofReal_one]
  let _ : IsProbabilityMeasure P := hp
  have hQP : Q ≪ P := withDensity_absolutelyContinuous' hM.ennreal_ofReal.aemeasurable
    (.of_forall (fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'))
  have hr : P.rnDeriv Q =ᵐ[Q] fun z => ENNReal.ofReal (weight v h z) :=
    Measure.rnDeriv_withDensity Q hM.ennreal_ofReal
  have hllr : llr Q P =ᵐ[Q] fun z => c-h*z := by
    filter_upwards [neg_llr hQP, hr] with z hz hrz
    have he : llr P Q z = h*z-c := by
      rw [llr,hrz,weight,ENNReal.toReal_ofReal (Real.exp_pos _).le]
      exact Real.log_exp _
    change -llr Q P z = llr P Q z at hz
    rw [he] at hz
    linarith
  have hL : Integrable (llr Q P) Q :=
    ((integrable_const c).sub (hz.const_mul h)).congr hllr.symm
  refine ⟨hp,?_⟩
  change (InformationTheory.klDiv Q P).toReal = c
  rw [InformationTheory.toReal_klDiv hQP hL,integral_congr_ae hllr,
    integral_sub (integrable_const c) (hz.const_mul h),integral_const_mul,
    hz0]
  simp
theorem canonical_gaussian_entropy (v : ℝ≥0) (h : ℝ) :
    let Q := gaussianReal 0 v
    let P := alternative Q v h
    IsProbabilityMeasure P ∧
      (InformationTheory.klDiv Q P).toReal = (v:ℝ)*h^2/2 := by
  dsimp only
  apply exact_reverse_entropy
  · exact integrable_of_mem_interior_integrableExpSet (by simp)
  · exact integral_id_gaussianReal
  · exact integrable_exp_mul_gaussianReal _
  · change mgf (fun z => z) (gaussianReal 0 v) h = _
    rw [mgf_fun_id_gaussianReal]
    simp

end RareLimitingGaussian
