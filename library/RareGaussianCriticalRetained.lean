module

public import RareGaussianProductGrid
public import RareRetainedRootArray

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology RealInnerProductSpace BigOperators ENNReal NNReal ProbabilityTheory
noncomputable section
namespace RareGaussianProductGrid
open RareFiniteCharacteristicGrid
theorem critical_log_slope_positive {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (hX : ∀ w, 0 ≤ X w)
    (hI : Integrable X μ) (hI₂ : Integrable (fun w => X w^(2:ℝ)) μ)
    (hIL : Integrable (fun w => X w^(2:ℝ)*Real.log (X w)) μ)
    {q : ℝ} (hq : q < 1) (hqM : (∫ w, X w ∂μ)=q)
    (h2 : (∫ w, X w^(2:ℝ) ∂μ)=1) :
    0 < ∫ w, X w^(2:ℝ)*Real.log (X w) ∂μ := by
  have he (w : Ω) : X w^(2:ℝ) - X w ≤ X w^(2:ℝ)*Real.log (X w) := by
    rw [Real.rpow_two]
    rcases (hX w).eq_or_lt with h | h
    · simp [← h]
    have hb := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h) (sq_nonneg (X w))
    convert hb using 1
    field_simp [h.ne']
  have hh := integral_mono (hI₂.sub hI) hIL he
  change (∫ w, X w^(2:ℝ)-X w ∂μ) ≤ _ at hh
  rw [integral_sub hI₂ hI,hqM,h2] at hh
  linarith

open RareRawStationaryBlock RareStationaryCharacteristicProduct ExcursionPerpetuityAtRoot in
theorem critical_retained_actual_weak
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
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝[>] 0)) :
    let c := (1-q)/q
    let D := fun m => n (a m) / RareBlockBudgets.block (a m)
    let Δ := ∫ w, ExcursionIncrement.inc 2 (perpetuity A w-1) ∂μ
    let M := ∫ w, (A 0 w)^(2:ℝ)*Real.log (A 0 w) ∂μ
    let θ : ℝ≥0 := ⟨2*(τ*((c^(2:ℝ)*Δ^2)/(2*M))), by
      have _hc : 0 ≤ c := div_nonneg (by linarith) hq0.le
      have hqM' : (∫ w, A 0 w ∂μ) = q := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hn 0)),
          hqM, ENNReal.toReal_ofReal hq0.le]
        exact (hA 0).aestronglyMeasurable
      have _hm : 0 ≤ M := (critical_log_slope_positive μ (A 0) (hn 0) (hIA 0) hkI hm
        hq1 hqM' hroot).le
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
  · have hqM' : (∫ w, A 0 w ∂μ) = q := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hn 0)),
        hqM, ENNReal.toReal_ofReal hq0.le]
      exact (hA 0).aestronglyMeasurable
    have hM := (critical_log_slope_positive μ (A 0) (hn 0) (hIA 0) hkI hm hq1 hqM' hroot).le
    positivity
  · intro u
    have hP := interior_stationary_critical_product μ A hA hn hd hi hne hq0 hq1 hqM hIA hkI hroot
      hna hm u h hH hh n hT
    simpa only [Function.comp_def,smul_smul] using hP.comp ha

end RareGaussianProductGrid
