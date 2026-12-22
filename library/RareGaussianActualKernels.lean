module

public import RareGaussianGridKernels

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators ENNReal NNReal ProbabilityTheory
noncomputable section
namespace RareGaussianProductGrid
open RareFiniteCharacteristicGrid RareRawStationaryBlock
open RareCompactExperiment RareVisibleCompactBridge

def score {Ω : Type*} (A : ℕ → Ω → ℝ) (q : ℝ) (a : ℕ → ℝ)
    (m : ℕ) (w : Ω) : ℝ :=
  a m * block ((1-q)/q) 0 (RareInteriorSchedule.interior q (a m)) (fun j => A j w)

-- Bounded budget for the dependent stationary experiment and kernel types.
set_option maxHeartbeats 1000000 in
theorem actual_compact_of_weak {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hi : iIndepFun A μ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (n : ℝ → ℕ) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝[>] 0))
    (v : ℝ≥0)
    (hw : ∀ (k : ℕ) (h : Fin k → ℝ), (∀ i, h i ∈ Icc (0:ℝ) 1) →
      TendstoInDistribution
        (fun m => gridLogs (N := n (a m)/RareBlockBudgets.block (a m)) h (score A q a m)) atTop
        (gaussianLogs v h)
        (μ := fun m => Measure.pi (fun _ : Fin (n (a m)/RareBlockBudgets.block (a m)) => μ))
        (μ' := gaussianReal 0 v)) :
    let N := fun m => n (a m)/RareBlockBudgets.block (a m)
    ∀ ε > 0, ∀ᶠ m in atTop, ∃ K : Kernel (Fin (N m) → Ω) ℝ,
      ∃ L : Kernel ℝ (Fin (N m) → Ω),
      IsMarkovKernel K ∧ IsMarkovKernel L ∧ ∀ h ∈ Icc (0:ℝ) 1,
        comparison K L
          (RareGridComparison.reweight (null N (fun _ => μ) m) (density N (score A q a) m h))
          (RareGridComparison.reweight (gaussianReal 0 v)
            (fun w => Real.exp (RareGaussianLogCharacteristic.logLikelihood v h w))) ε := by
  classical
  intro N ε hε
  let C := (1-q)/q
  let ok (m : ℕ) := 0≤a m ∧ a m * RareInteriorSchedule.interior q (a m) * (C+1) ≤ 1/2
  have hok : ∀ᶠ m in atTop, ok m := by
    have hl : Tendsto (fun x : ℝ => (C+1)*(x*(RareBlockBudgets.block x:ℝ)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using RareBlockBudgets.terminal.const_mul (C+1)
    have hel := hl.eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num))
    have he := ha.eventually hel
    have hpos : ∀ᶠ m in atTop, 0<a m := ha.eventually self_mem_nhdsWithin
    filter_upwards [he,hpos] with m hm hp
    refine ⟨hp.le,?_⟩
    have hc : 0≤C+1 := by dsimp [C]; positivity
    have h₁ : (RareInteriorSchedule.interior q (a m):ℝ) ≤ RareBlockBudgets.block (a m) :=
      Nat.cast_le.mpr (Nat.sub_le ..)
    have hc' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hp.le) hc
    exact hc'.trans (by simpa [mul_comm, mul_left_comm, mul_assoc] using hm.le)
  let z (m : ℕ) (w : Ω) := if ok m then score A q a m w else 0
  have ze (m : ℕ) (hm : ok m) : z m = score A q a m := by
    funext w
    exact ite_eq_left hm
  have z0 (m : ℕ) (hm : ¬ok m) : z m = 0 := by
    funext w
    exact ite_eq_right hm
  have mz (m : ℕ) : Measurable (z m) := by
    by_cases hm : ok m
    · rw [ze m hm]
      exact ((measurable_block _ _ _).comp (Measurable.of_eval hA)).const_mul _
    · rw [z0 m hm]
      exact measurable_const
  have iz (m : ℕ) : Integrable (z m) μ := by
    by_cases hm : ok m
    · rw [ze m hm]
      exact (score_block_mean μ A hA hn hi hq0 hq1 hqM
        (RareInteriorSchedule.interior q (a m)) (a m)).1
    · rw [z0 m hm]
      exact integrable_zero _ _ _
  have cz (m : ℕ) : (∫ w, z m w ∂μ)=0 := by
    by_cases hm : ok m
    · rw [ze m hm]
      exact (score_block_mean μ A hA hn hi hq0 hq1 hqM
        (RareInteriorSchedule.interior q (a m)) (a m)).2
    · simp only [z0 m hm,Pi.zero_apply,integral_zero]
  have bz (m : ℕ) (w : Ω) : -(1/2:ℝ) ≤ z m w := by
    by_cases hm : ok m
    · rw [ze m hm]
      exact one_mul (score A q a m w) ▸ score_block_lower A hn hq0 hq1
        (RareInteriorSchedule.interior q (a m)) hm.1 (H := 1) (by norm_num)
        (by simpa only [one_mul] using hm.2) w
    · rw [z0 m hm]
      norm_num
  have hw' (k : ℕ) (h : Fin k → ℝ) (hh : ∀ i, h i ∈ Icc (0:ℝ) 1) :
      TendstoInDistribution (fun m => gridLogs (N := N m) h (z m)) atTop
        (gaussianLogs v h) (μ := fun m => Measure.pi fun _ : Fin (N m) => μ)
        (μ' := gaussianReal 0 v) := by
    refine ⟨fun m => (mGrid h (z m) (mz m)).aemeasurable,(mGaussian v h).aemeasurable,?_⟩
    apply (hw k h hh).tendsto.congr'
    filter_upwards [hok] with m hm
    apply Subtype.ext
    rw [ze m hm]
  have hh := gaussian_of_weak_compact μ N z mz iz bz cz v hw' ε hε
  filter_upwards [hok,hh] with m hm hc
  have hdens : density N z m = density N (score A q a) m := by
    funext h w
    unfold density
    rw [ze m hm]
  rw [hdens] at hc
  exact hc

end RareGaussianProductGrid
