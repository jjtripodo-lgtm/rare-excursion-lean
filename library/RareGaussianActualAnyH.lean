module

public import RareGaussianActualKernels
public import RareGaussianAnyH

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators ENNReal NNReal ProbabilityTheory
noncomputable section
namespace RareGaussianProductGrid
open RareFiniteCharacteristicGrid RareRawStationaryBlock
open RareCompactExperiment RareVisibleCompactBridge

-- Bounded budget for the dependent stationary experiment and kernel types.
set_option maxHeartbeats 1000000 in
theorem actual_compact_of_weak_at {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hi : iIndepFun A μ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (n : ℝ → ℕ) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝[>] 0))
    (v : ℝ≥0) {H : ℝ} (hH : 0 < H)
    (hw : ∀ (k : ℕ) (h : Fin k → ℝ), (∀ i, h i ∈ Icc (0:ℝ) H) →
      TendstoInDistribution
        (fun m => gridLogs (N := n (a m)/RareBlockBudgets.block (a m)) h (score A q a m)) atTop
        (gaussianLogs v h)
        (μ := fun m => Measure.pi (fun _ : Fin (n (a m)/RareBlockBudgets.block (a m)) => μ))
        (μ' := gaussianReal 0 v)) :
    let N := fun m => n (a m)/RareBlockBudgets.block (a m)
    ∀ ε > 0, ∀ᶠ m in atTop, ∃ K : Kernel (Fin (N m) → Ω) ℝ,
      ∃ L : Kernel ℝ (Fin (N m) → Ω),
      IsMarkovKernel K ∧ IsMarkovKernel L ∧ ∀ h ∈ Icc (0:ℝ) H,
        comparison K L
          (RareGridComparison.reweight (null N (fun _ => μ) m) (density N (score A q a) m h))
          (RareGridComparison.reweight (gaussianReal 0 v)
            (fun w => Real.exp (RareGaussianLogCharacteristic.logLikelihood v h w))) ε := by
  classical
  intro N ε hε
  let C := (1-q)/q
  let ok (m : ℕ) := 0≤a m ∧ H*a m * RareInteriorSchedule.interior q (a m) * (C+1) ≤ 1/2
  have hok : ∀ᶠ m in atTop, ok m := by
    have hl : Tendsto (fun x : ℝ => (H*(C+1))*(x*(RareBlockBudgets.block x:ℝ)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using RareBlockBudgets.terminal.const_mul (H*(C+1))
    have hel := hl.eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num))
    have he := ha.eventually hel
    have hpos : ∀ᶠ m in atTop, 0<a m := ha.eventually self_mem_nhdsWithin
    filter_upwards [he,hpos] with m hm hp
    refine ⟨hp.le,?_⟩
    have hc : 0≤C+1 := by dsimp [C]; positivity
    have h₁ : (RareInteriorSchedule.interior q (a m):ℝ) ≤ RareBlockBudgets.block (a m) :=
      Nat.cast_le.mpr (Nat.sub_le ..)
    have hc' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hH.le hp.le)) hc
    exact hc'.trans (by simpa [mul_comm, mul_left_comm, mul_assoc] using hm.le)
  let z (m : ℕ) (w : Ω) := if ok m then H * score A q a m w else 0
  have ze (m : ℕ) (hm : ok m) : z m = (fun w => H * score A q a m w) := by
    funext w
    exact ite_eq_left hm
  have z0 (m : ℕ) (hm : ¬ok m) : z m = 0 := by
    funext w
    exact ite_eq_right hm
  have mz (m : ℕ) : Measurable (z m) := by
    by_cases hm : ok m
    · rw [ze m hm]
      exact (((measurable_block _ _ _).comp (Measurable.of_eval hA)).const_mul _).const_mul _
    · rw [z0 m hm]
      exact measurable_const
  have iz (m : ℕ) : Integrable (z m) μ := by
    by_cases hm : ok m
    · rw [ze m hm]
      exact ((score_block_mean μ A hA hn hi hq0 hq1 hqM
        (RareInteriorSchedule.interior q (a m)) (a m)).1).const_mul H
    · rw [z0 m hm]
      exact integrable_zero _ _ _
  have cz (m : ℕ) : (∫ w, z m w ∂μ)=0 := by
    by_cases hm : ok m
    · rw [ze m hm]
      rw [integral_const_mul, show (∫ w, score A q a m w ∂μ) = 0 from
        (score_block_mean μ A hA hn hi hq0 hq1 hqM
          (RareInteriorSchedule.interior q (a m)) (a m)).2,mul_zero]
    · simp only [z0 m hm,Pi.zero_apply,integral_zero]
  have bz (m : ℕ) (w : Ω) : -(1/2:ℝ) ≤ z m w := by
    by_cases hm : ok m
    · rw [ze m hm]
      exact score_block_lower A hn hq0 hq1
        (RareInteriorSchedule.interior q (a m)) hm.1 hH.le hm.2 w
    · rw [z0 m hm]
      norm_num
  have hw' (k : ℕ) (h : Fin k → ℝ) (hh : ∀ i, h i ∈ Icc (0:ℝ) 1) :
      TendstoInDistribution (fun m => gridLogs (N := N m) h (z m)) atTop
        (gaussianLogs v (fun i => H*h i)) (μ := fun m => Measure.pi fun _ : Fin (N m) => μ)
        (μ' := gaussianReal 0 v) := by
    refine ⟨fun m => (mGrid h (z m) (mz m)).aemeasurable,(mGaussian v (fun i => H*h i)).aemeasurable,?_⟩
    have hb (i : Fin k) : H*h i ∈ Icc (0:ℝ) H :=
      ⟨mul_nonneg hH.le (hh i).1, mul_le_of_le_one_right hH.le (hh i).2⟩
    apply (hw k (fun i => H*h i) hb).tendsto.congr' 
    filter_upwards [hok] with m hm
    apply Subtype.ext
    rw [ze m hm]
    have e : gridLogs (N := N m) (fun i => H*h i) (score A q a m) =
        gridLogs h (fun w => H * score A q a m w) := by
      funext w
      unfold gridLogs
      congr 1
      funext j
      apply Finset.sum_congr rfl
      intro i _
      change Real.log (1 + H*h j * score A q a m (w i)) =
        Real.log (1 + h j * (H * score A q a m (w i)))
      rw [mul_comm H (h j),mul_assoc]
    rw [e]
  have hh := scaled_gaussian_of_weak_compact μ N z mz iz bz cz v H hw' ε hε
  filter_upwards [hok,hh] with m hm hc
  obtain ⟨K,L,hK,hL,hC⟩ := hc
  refine ⟨K,L,hK,hL,fun h hh => ?_⟩
  have hnorm : h/H ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hh.1 hH.le,(div_le_one hH).mpr hh.2⟩
  have hc := hC (h/H) hnorm
  have hmul : H*(h/H) = h := by field_simp
  have hdens : density N z m (h/H) = density N (score A q a) m h := by
    funext w
    unfold density RareRawProductStrip.joint
    rw [ze m hm]
    apply Finset.prod_congr rfl
    intro i _
    change 1+(h/H)*(H*score A q a m (w i)) = 1+h*score A q a m (w i)
    rw [← mul_assoc,mul_comm (h/H) H,hmul]
  rw [hdens,hmul] at hc
  exact hc

end RareGaussianProductGrid
