module

public import ExcursionTiltedLogJoin

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ExcursionConvolutionOccupation
open ExcursionHarmonicEnergy ExcursionRenewalEquation
noncomputable section

def win (F : Measure ℝ) (b x : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ y, (Icc b (b+1)).indicator (fun _ => (1 : ℝ≥0∞)) (x+y) ∂convolutionPowers F n

theorem win_meas (F : Measure ℝ) [IsProbabilityMeasure F] (b : ℝ) (n : ℕ) :
    Measurable (fun x => win F b x n) := by
  let _ := powers_prob F n
  have hm : Measurable (Function.uncurry (fun x y : ℝ =>
      (Icc b (b+1)).indicator (fun _ => (1 : ℝ≥0∞)) (x+y))) :=
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator measurableSet_Icc).comp measurable_add
  exact hm.lintegral_prod_right

theorem win_step (F : Measure ℝ) [IsProbabilityMeasure F] (b x : ℝ) (n : ℕ) :
    win F b x (n+1) = ∫⁻ w, win F b (x+w) n ∂F := by
  let _ := powers_prob F n
  have hm : Measurable (fun y : ℝ => (Icc b (b+1)).indicator (fun _ => (1 : ℝ≥0∞)) (x+y)) :=
    (measurable_const.indicator measurableSet_Icc).comp (measurable_const.add measurable_id)
  rw [win, convolutionPowers, Measure.conv_comm, Measure.lintegral_conv hm]
  simp only [win, add_assoc]

theorem win_inside (F : Measure ℝ) [IsProbabilityMeasure F] (b x : ℝ)
    (hx : x ∈ Icc b (b+1)) {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    win F b x n ≤ ENNReal.ofReal (Real.exp θ) *
      (∫⁻ w, ENNReal.ofReal (Real.exp (-θ*w)) ∂F)^n := by
  unfold win
  rw [← convolution_exp F (-θ) n, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  change (Icc b (b+1)).indicator (fun _ => (1 : ℝ≥0∞)) (x+y) ≤
    ENNReal.ofReal (Real.exp θ) * ENNReal.ofReal (Real.exp (-θ*y))
  by_cases hy : x+y ∈ Icc b (b+1)
  · rw [indicator_of_mem hy, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_zero, Real.exp_le_exp]
    have hb : y ≤ 1 := by linarith [hx.1, hy.2]
    have hh := mul_nonneg hθ.le (sub_nonneg.mpr hb)
    nlinarith only [hh]
  · rw [indicator_of_notMem hy]
    exact bot_le

theorem finite_win_bound (F : Measure ℝ) [IsProbabilityMeasure F] (b : ℝ)
    {θ : ℝ} (hθ : 0 < θ) (N : ℕ) (x : ℝ) :
    (∑ n ∈ Finset.range N, win F b x n) ≤
      ENNReal.ofReal (Real.exp θ) * (1-(∫⁻ w, ENNReal.ofReal (Real.exp (-θ*w)) ∂F))⁻¹ := by
  let m := ∫⁻ w, ENNReal.ofReal (Real.exp (-θ*w)) ∂F
  let C := ENNReal.ofReal (Real.exp θ) * (1-m)⁻¹
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    by_cases hx : x ∈ Icc b (b+1)
    · calc
        _ ≤ ∑ n ∈ Finset.range (N+1), ENNReal.ofReal (Real.exp θ) * m^n :=
          Finset.sum_le_sum fun n _ => win_inside F b x hx hθ n
        _ ≤ ∑' n, ENNReal.ofReal (Real.exp θ) * m^n := sum_le_tsum _
        _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    · rw [Finset.sum_range_succ', show win F b x 0 = 0 by
            simp [win, convolutionPowers, lintegral_dirac, hx], add_zero]
      simp_rw [win_step]
      rw [← lintegral_finsetSum']
      · have h := lintegral_mono (μ := F) (f := fun w => ∑ n ∈ Finset.range N, win F b (x+w) n)
          (g := fun _ => C) (fun w => ih (x+w))
        simpa only [lintegral_const, measure_univ, mul_one] using h
      · intro n _
        exact ((win_meas F b n).comp (measurable_const.add measurable_id)).aemeasurable

theorem uniform_unit_potential (F : Measure ℝ) [IsProbabilityMeasure F]
    {θ : ℝ} (hθ : 0 < θ) (b : ℝ) :
    (Measure.sum (convolutionPowers F)) (Icc b (b+1)) ≤
      ENNReal.ofReal (Real.exp θ) * (1-(∫⁻ w, ENNReal.ofReal (Real.exp (-θ*w)) ∂F))⁻¹ := by
  rw [Measure.sum_apply _ measurableSet_Icc]
  have hwin (n : ℕ) : win F b 0 n = (convolutionPowers F n) (Icc b (b+1)) := by
    simp only [win, zero_add]
    exact lintegral_indicator_one measurableSet_Icc
  simp_rw [← hwin]
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le (fun N => finite_win_bound F b hθ N 0)

theorem uniform_tilted_potential (ν : Measure NNReal) {κ p : ℝ} (hp : 0 < p) (hpk : p < κ)
    (hr : ∫⁻ a, density κ a ∂ν = 1) (hm : (∫⁻ a, density p a ∂ν) < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ b : ℝ,
      (Measure.sum (convolutionPowers (tiltedLog ν κ))) (Icc b (b+1)) ≤ C := by
  let _ := tiltedLog_prob ν hr
  let C := ENNReal.ofReal (Real.exp (κ-p)) * (1-(∫⁻ a, density p a ∂ν))⁻¹
  refine ⟨C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hm))), ?_⟩
  intro b
  have h := uniform_unit_potential (tiltedLog ν κ) (sub_pos.mpr hpk) b
  rw [tiltedLog_lintegral ν hp hpk] at h
  exact h

end
end ExcursionConvolutionOccupation
