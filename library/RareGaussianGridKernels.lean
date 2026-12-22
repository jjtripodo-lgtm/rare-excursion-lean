module

public import RareGaussianProductGrid
public import RareCompactExperiment

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators ENNReal NNReal ProbabilityTheory
noncomputable section
namespace RareGaussianProductGrid
open RareFiniteCharacteristicGrid RareRawStationaryBlock

theorem grid_likelihood_prod {k N : ℕ} {Ω : Type*}
    (h : Fin k → ℝ) (X : Ω → ℝ) (x : Fin N → Ω) (j : Fin k)
    (hp : ∀ i, 0 < 1 + h j * X (x i)) :
    toLikelihood (gridLogs h X x) j = ∏ i, (1 + h j * X (x i)) := by
  change Real.exp (∑ i, Real.log (1 + h j * X (x i))) = _
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl (fun i _ => Real.exp_log (hp i))

theorem gaussian_likelihood_mean {k : ℕ} (v : ℝ≥0) (h : Fin k → ℝ) (j : Fin k) :
    Integrable (fun z => toLikelihood (gaussianLogs v h z) j) (gaussianReal 0 v) ∧
      (∫ z, toLikelihood (gaussianLogs v h z) j ∂gaussianReal 0 v) = 1 := by
  let d := - (v:ℝ) * (h j)^2 / 2
  have he (z : ℝ) : toLikelihood (gaussianLogs v h z) j =
      Real.exp d * Real.exp (h j*z) := by
    change Real.exp (h j*z-(v:ℝ)*(h j)^2/2) = _
    rw [← Real.exp_add]
    congr 1
    dsimp [d]
    ring
  simp_rw [he]
  refine ⟨(integrable_exp_mul_gaussianReal _).const_mul _,?_⟩
  rw [integral_const_mul]
  change Real.exp d * mgf (fun x => x) (gaussianReal 0 v) (h j) = 1
  rw [mgf_fun_id_gaussianReal,← Real.exp_add]
  simp [d]
  ring

set_option maxHeartbeats 600000 in
theorem score_block_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hi : iIndepFun A μ) {q : ℝ} (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (d : ℕ) (a : ℝ) :
    Integrable (fun w => a * block ((1-q)/q) 0 d (fun j => A j w)) μ ∧
      (∫ w, a * block ((1-q)/q) 0 d (fun j => A j w) ∂μ) = 0 := by
  let C := (1-q)/q
  have z (i : ℕ) := single_visit_mean_one A hA hi hn q hq0 hq1 hqM i
  have hi' (i : ℕ) : Integrable (fun w => Z C i (fun j => A j w)-1) μ :=
    (z i).1.sub (integrable_const 1)
  have hB : Integrable (fun w => block C 0 d (fun j => A j w)) μ :=
    integrable_finsetSum _ (fun i _ => hi' (0+i))
  have iz (i : ℕ) : (∫ w, Z C i (fun j => A j w)-1 ∂μ)=0 := by
    rw [integral_sub (z i).1 (integrable_const 1),(z i).2]
    simp
  have hB0 : (∫ w, block C 0 d (fun j => A j w) ∂μ)=0 := by
    rw [show (fun w => block C 0 d (fun j => A j w)) =
      (fun w => ∑ i ∈ Finset.range d, (Z C i (fun j => A j w)-1)) by simp [block],
      integral_finsetSum _ (fun i _ => hi' i)]
    exact Finset.sum_eq_zero (fun i _ => iz i)
  refine ⟨hB.const_mul _,?_⟩
  change (∫ w, a * block C 0 d (fun j => A j w) ∂μ) = 0
  rw [integral_const_mul,hB0,mul_zero]

theorem score_block_lower (A : ℕ → Ω → ℝ) (hn : ∀ n w, 0 ≤ A n w)
    {q : ℝ} (hq0 : 0<q) (hq1 : q<1) (d : ℕ) {a H : ℝ}
    (ha : 0≤a) (hH : 0≤H) (hsmall : H*a*d*(((1-q)/q)+1) ≤ 1/2)
    (w : Ω) :
    -(1/2:ℝ) ≤ H * (a * block ((1-q)/q) 0 d (fun j => A j w)) := by
  let C := (1-q)/q
  have hC : 0 ≤ C := div_nonneg (by linarith) hq0.le
  have hz (i : ℕ) : -C ≤ Z C i (fun j => A j w) := by
    have hb : 0 ≤ ExcursionPerpetuityAtRoot.perpetuity (fun j (b : ℕ → ℝ) => b j)
        (fun j => A (i+j) w) := by
      apply tsum_nonneg
      intro n
      exact Finset.prod_nonneg (fun j _ => hn (i+j) w)
    unfold Z
    nlinarith [mul_nonneg hC hb]
  have he : -(d:ℝ)*(C+1) ≤ block C 0 d (fun j => A j w) := by
    unfold block
    calc
      _ = ∑ i ∈ Finset.range d, -(C+1) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by linarith [hz (0+i)])
  have hh := mul_le_mul_of_nonneg_left he (mul_nonneg hH ha)
  dsimp [C] at *
  linarith only [hsmall, show -(H*a*d*((1-q)/q+1)) ≤ H*(a*block ((1-q)/q) 0 d (fun j => A j w)) by
    calc
      _ = H*a*(-(d:ℝ)*((1-q)/q+1)) := by ring
      _ ≤ H*a*block ((1-q)/q) 0 d (fun j => A j w) := hh
      _ = _ := by ring]

open RareCompactExperiment RareVisibleCompactBridge in
theorem gaussian_of_weak_compact {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (N : ℕ → ℕ) (z : ℕ → Ω → ℝ)
    (mz : ∀ n, Measurable (z n)) (iz : ∀ n, Integrable (z n) μ)
    (bz : ∀ n w, -(1/2:ℝ) ≤ z n w) (cz : ∀ n, ∫ w, z n w ∂μ = 0)
    (v : ℝ≥0)
    (hw : ∀ (k : ℕ) (h : Fin k → ℝ), (∀ i, h i ∈ Icc (0:ℝ) 1) →
      TendstoInDistribution (fun m => gridLogs (N := N m) h (z m)) atTop
        (gaussianLogs v h) (μ := fun m => Measure.pi (fun _ : Fin (N m) => μ))
        (μ' := gaussianReal 0 v)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∃ K : Kernel (Fin (N n) → Ω) ℝ, ∃ L : Kernel ℝ (Fin (N n) → Ω),
      IsMarkovKernel K ∧ IsMarkovKernel L ∧ ∀ a ∈ Icc (0:ℝ) 1,
        RareCompactExperiment.comparison K L
          (RareGridComparison.reweight (null N (fun _ => μ) n) (density N z n a))
          (RareGridComparison.reweight (gaussianReal 0 v)
            (fun w => Real.exp (RareGaussianLogCharacteristic.logLikelihood v a w))) ε := by
  let g := RareGaussianLogCharacteristic.logLikelihood v
  have eqg (a w : ℝ) :
      toLikelihood (gaussianLogs v (fun _ : Fin 1 => a) w) 0 = Real.exp (g a w) := rfl
  apply visible_product_compact N (fun _ => μ) (gaussianReal 0 v) z g
  · intro a _
    exact (measurable_pi_apply (0:Fin 1)).comp
      (RareGaussianExperiment.logs_measurable v (fun _ : Fin 1 => a))
  · intro a _
    simpa only [eqg] using (gaussian_likelihood_mean v (fun _ : Fin 1 => a) 0).1
  · intro a _
    simpa only [eqg] using (gaussian_likelihood_mean v (fun _ : Fin 1 => a) 0).2
  · exact mz
  · exact iz
  · exact bz
  · exact cz
  · intro k h hh t
    have hx := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (hw k h hh).tendsto t
    have eq₁ (m : ℕ) : logGrid (fun j w => Real.log (density N z m (h j) w)) =
        gridLogs h (z m) := by
      funext w
      unfold logGrid gridLogs
      congr 1
      funext j
      change Real.log (∏ i, (1 + h j * z m (w i))) = ∑ i, Real.log (1 + h j * z m (w i))
      apply Real.log_prod
      intro i _
      have hb := bz m (w i)
      have h₀ := (hh j).1
      have h₁ := (hh j).2
      have he := mul_le_mul_of_nonneg_left hb h₀
      exact (show 0 < 1 + h j * z m (w i) by linarith).ne'
    rw [show logGrid (fun i => g (h i)) = gaussianLogs v h by rfl]
    simp_rw [eq₁, null]
    exact hx

end RareGaussianProductGrid
