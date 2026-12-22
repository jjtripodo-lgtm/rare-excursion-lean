module

public import RareGridMain
public import RareGaussianExperiment
public import RareStationaryRegularArray
public import RareStationaryCriticalArray

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology RealInnerProductSpace BigOperators ENNReal NNReal ProbabilityTheory
noncomputable section
namespace RareGaussianProductGrid
open RareFiniteCharacteristicGrid RareBlockCharacteristic

def gaussianLogs {k : ℕ} (v : ℝ≥0) (h : Fin k → ℝ) (z : ℝ) : Grid k :=
  WithLp.toLp 2 (RareGaussianExperiment.logs v h z)

theorem mGaussian {k : ℕ} (v : ℝ≥0) (h : Fin k → ℝ) :
    Measurable (gaussianLogs v h) :=
  (MeasurableEquiv.toLp 2 _).measurable.comp (RareGaussianExperiment.logs_measurable v h)

def gridLogs {k N : ℕ} {Ω : Type*} (h : Fin k → ℝ) (X : Ω → ℝ)
    (x : Fin N → Ω) : Grid k :=
  WithLp.toLp 2 (fun j => ∑ i, Real.log (1 + h j * X (x i)))

theorem mGrid {k N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (h : Fin k → ℝ) (X : Ω → ℝ) (mX : Measurable X) : Measurable (@gridLogs k N Ω h X) := by
  apply (MeasurableEquiv.toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro j
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_const.add (measurable_const.mul (mX.comp (measurable_pi_apply i)))).log

theorem charFun_grid {k N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Fin k → ℝ)
    (X : Ω → ℝ) (mX : Measurable X) (t : Grid k) :
    charFun ((Measure.pi (fun _ : Fin N => μ)).map (gridLogs h X)) t =
      (∫ w, osc t.ofLp h (X w) ∂μ)^N := by
  rw [charFun_apply, integral_map (mGrid h X mX).aemeasurable]
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gridLogs]
    have E (x : Fin N → Ω) : Complex.exp
        ((↑(∑ i : Fin k, t.ofLp i * ∑ j : Fin N, Real.log (1 + h i * X (x j)) : ℝ) : ℂ) *
           Complex.I) = ∏ j, osc t.ofLp h (X (x j)) := by
      simp only [osc,phase]
      rw [← Complex.exp_sum]
      congr 1
      simp_rw [mul_comm Complex.I]
      rw [← Finset.sum_mul]
      congr 1
      norm_cast
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    simp_rw [E]
    simpa using (integral_fintype_prod_eq_pow (ι := Fin N) (μ := μ) (fun w => osc t.ofLp h (X w)))
  · exact Continuous.aestronglyMeasurable (by fun_prop)

theorem test₂_gaussian {k : ℕ} (h u : Fin k → ℝ) (c : ℝ) :
    Complex.exp (c • test₂ u h 0) =
      Complex.exp (-(c:ℂ) *
        ((↑(∑ i, u i * h i^2 : ℝ) : ℂ) * Complex.I +
          (↑(∑ i, u i * h i : ℝ) : ℂ)^2)) := by
  simp only [test₂, osc, phase, phase₁, phase₂, mul_zero, add_zero, Real.log_one,
    Finset.sum_const_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul, add_zero,
    div_one, one_pow,
    Complex.real_smul]
  rw [Finset.sum_neg_distrib, Complex.ofReal_neg]
  congr 1
  linear_combination (c:ℂ) * (↑(∑ i, u i * h i : ℝ) : ℂ)^2 * Complex.I_sq

theorem charFun_gaussian {k : ℕ} (v : ℝ≥0) (h : Fin k → ℝ) (t : Grid k) :
    charFun ((gaussianReal 0 v).map (gaussianLogs v h)) t =
      Complex.exp (-((v:ℝ):ℂ) / 2 *
        ((↑(∑ i, t.ofLp i * (h i)^2 : ℝ) : ℂ) * Complex.I +
          (↑(∑ i, t.ofLp i * h i : ℝ) : ℂ)^2)) := by
  rw [charFun_apply,integral_map (mGaussian v h).aemeasurable]
  · have E := RareGaussianLogCharacteristic.finite_grid_characteristic v h t.ofLp
    rw [charFun_apply, integral_map] at E
    · convert E using 1
      simp [PiLp.inner_apply,RCLike.inner_apply,gaussianLogs,
        RareGaussianExperiment.logs,RareGaussianLogCharacteristic.logLikelihood,
        mul_comm]
    · apply Measurable.aemeasurable
      exact Finset.measurable_sum _ fun i _ =>
        measurable_const.mul ((measurable_const.mul measurable_id).sub measurable_const)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact Continuous.aestronglyMeasurable (by fun_prop)


theorem gaussian_product_weak {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Fin k → ℝ)
    (N : ℕ → ℕ) (X : ℕ → Ω → ℝ) (mX : ∀ n, Measurable (X n))
    (c : ℝ) (hc : 0 ≤ c)
    (hl : ∀ u : Fin k → ℝ, Tendsto (fun n => (∫ w, osc u h (X n w) ∂μ)^N n) atTop
        (𝓝 (Complex.exp (c • test₂ u h 0)))) :
    let v : ℝ≥0 := ⟨2*c, by positivity⟩
    TendstoInDistribution (fun n => gridLogs (N := N n) h (X n)) atTop
      (gaussianLogs v h)
      (μ := fun n => Measure.pi (fun _ : Fin (N n) => μ))
      (μ' := gaussianReal 0 v) := by
  let v : ℝ≥0 := ⟨2*c, by positivity⟩
  change TendstoInDistribution (fun n => gridLogs (N := N n) h (X n)) atTop
    (gaussianLogs v h) (μ := fun n => Measure.pi (fun _ : Fin (N n) => μ))
    (μ' := gaussianReal 0 v)
  apply TendstoInDistribution.of_tendsto_charFun
    (fun n => (mGrid h (X n) (mX n)).aemeasurable)
    (mGaussian _ h).aemeasurable
  intro t
  simp_rw [charFun_grid μ h _ (mX _) t]
  rw [charFun_gaussian]
  have he := hl t.ofLp
  rw [test₂_gaussian] at he
  have hv : ((v:ℝ):ℂ)/2 = (c:ℂ) := by
    change ((↑(2*c : ℝ):ℂ)/2) = _
    push_cast
    ring
  simpa only [neg_div, hv] using he

open RareRawStationaryBlock RareStationaryCharacteristicProduct ExcursionPerpetuityAtRoot in
theorem regular_actual_weak
    {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ) (hi : iIndepFun A μ)
    {q H : ℝ} (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (hIA : ∀ n, Integrable (A n) μ)
    (hI₂ : Integrable (fun w => (A 0 w)^(2:ℝ)) μ)
    (hSub : (∫ w, (A 0 w)^(2:ℝ) ∂μ)<1)
    (h : Fin k → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H)
    (n : ℝ → ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hT : Tendsto (fun a => (n a:ℝ)*a^2) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝[>] 0)) :
    let c := (1-q)/q
    let D := fun m => n (a m) / RareBlockBudgets.block (a m)
    let V := ∫ w, (Z c 0 (fun j => A j w)-1)^2 ∂μ
    let θ : ℝ≥0 := ⟨2*(τ*(V*(q/(1-q)+1/2))), by
      have _hv : 0 ≤ V := integral_nonneg (fun _ => sq_nonneg _)
      positivity⟩
    let X (m : ℕ) (w : Ω) :=
      a m * block c 0 (RareInteriorSchedule.interior q (a m)) (fun j => A j w)
    TendstoInDistribution (fun m => gridLogs (N := D m) h (X m)) atTop
      (gaussianLogs θ h)
      (μ := fun m => Measure.pi (fun _ : Fin (D m) => μ)) (μ' := gaussianReal 0 θ) := by
  dsimp only
  apply gaussian_product_weak
  · intro m
    exact ((measurable_block _ _ _).comp (Measurable.of_eval hA)).const_mul _
  · have hv : (0:ℝ) ≤ ∫ w, (Z ((1-q)/q) 0 (fun j => A j w)-1)^2 ∂μ :=
      integral_nonneg (fun _ => sq_nonneg _)
    positivity
  · intro u
    have hP := interior_stationary_regular_product μ A hA hn hd hi hq0 hq1 hqM hIA hI₂ hSub
      u h hH hh n hT
    simpa only [Function.comp_def,smul_smul] using hP.comp ha


open RareRawStationaryBlock RareStationaryCharacteristicProduct ExcursionPerpetuityAtRoot in
theorem critical_actual_weak
    {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hi : iIndepFun A μ) (hne : ¬ A 0 =ᵐ[μ] fun _ => (1:ℝ))
    {q H : ℝ} (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (hIA : ∀ n, Integrable (A n) μ)
    (hkI : Integrable (fun w => (A 0 w)^(2:ℝ)) μ)
    (hroot : (∫ w, (A 0 w)^(2:ℝ) ∂μ)=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂μ,
      0 < A 0 w → Real.log (A 0 w) ∈ AddSubgroup.zmultiples b))
    (hm : Integrable (fun w => (A 0 w)^(2:ℝ)*Real.log (A 0 w)) μ)
    (h : Fin k → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H)
    (n : ℝ → ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hT : Tendsto (fun a => (n a:ℝ)*RareCriticalInnovation.ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝[>] 0))
    (hM : 0 ≤ ∫ w, (A 0 w)^(2:ℝ)*Real.log (A 0 w) ∂μ) :
    let c := (1-q)/q
    let D := fun m => n (a m) / RareBlockBudgets.block (a m)
    let Δ := ∫ w, ExcursionIncrement.inc 2 (perpetuity A w-1) ∂μ
    let M := ∫ w, (A 0 w)^(2:ℝ)*Real.log (A 0 w) ∂μ
    let θ : ℝ≥0 := ⟨2*(τ*((c^(2:ℝ)*Δ^2)/(2*M))), by
      have _hc : 0 ≤ c := div_nonneg (by linarith) hq0.le
      have _hm : 0 ≤ M := hM
      positivity⟩
    let X (m : ℕ) (w : Ω) :=
      a m * block c 0 (RareBlockBudgets.block (a m)) (fun j => A j w)
    TendstoInDistribution (fun m => gridLogs (N := D m) h (X m)) atTop
      (gaussianLogs θ h)
      (μ := fun m => Measure.pi (fun _ : Fin (D m) => μ)) (μ' := gaussianReal 0 θ) := by
  dsimp only
  apply gaussian_product_weak
  · intro m
    exact ((measurable_block _ _ _).comp (Measurable.of_eval hA)).const_mul _
  · positivity
  · intro u
    have hP := stationary_critical_product μ A hA hn hd hi hne hq0 hq1 hqM hIA hkI hroot
      hna hm u h hH hh n hT
    simpa only [Function.comp_def,smul_smul] using hP.comp ha

end RareGaussianProductGrid
