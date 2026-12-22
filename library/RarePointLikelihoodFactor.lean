module

public import RareShellSupport
public import RareActualShellCutoff
public import RareFactorLimit

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RareCutoffCompound
open RareCommonLikelihood
noncomputable section

def cutoffJump (h δ : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioi δ).indicator (fun x => ENNReal.ofReal (Real.log (1+h*x)))

theorem measurable_cutoffJump (h δ : ℝ) : Measurable (cutoffJump h δ) :=
  (((measurable_const.add (measurable_const.mul measurable_id)).log).ennreal_ofReal).indicator measurableSet_Ioi

def pointCutoffLog (κ R h : ℝ) (n : ℕ) (m : Measure ℝ) : ℝ :=
  (∫⁻ x, cutoffJump h (delta n) x ∂m).toReal - ∫ x, h*x ∂levyCut κ R (delta n)

theorem measurable_pointCutoffLog (κ R h : ℝ) (n : ℕ) :
    Measurable (pointCutoffLog κ R h n) :=
  (Measure.measurable_lintegral (measurable_cutoffJump _ _)).ennreal_toReal.sub measurable_const

theorem delta_anti : Antitone delta := (strictAnti_nat_of_succ_lt delta_succ_lt).antitone

theorem shell_above_cutoff {i n : ℕ} (hi : i≤n) {x : ℝ} (hx : x ∈ shellRegion i) : delta n < x := by
  cases i with
  | zero => exact (delta_anti hi).trans_lt hx
  | succ i => exact (delta_anti hi).trans_lt hx.1

theorem shell_below_cutoff {i n : ℕ} (hi : n < i) {x : ℝ} (hx : x ∈ shellRegion i) : x ≤ delta n := by
  cases i with
  | zero => omega
  | succ i => exact hx.2.trans (delta_anti (Nat.le_of_lt_succ hi))

-- Bounded dependent finite sum elaboration on count-mark tapes.
set_option maxHeartbeats 800000 in
theorem pointCutoff_factor_succ {κ R h : ℝ} (hk1 : 1<κ) (hk2 : κ<2) (hR : 0<R)
    (hh : 0≤h) (n : ℕ) :
    shellCutoff κ R h (n+1) =ᵐ[fullTape κ R]
      pointCutoffLog κ R h n ∘ shellPointProcess := by
  filter_upwards [fullTape_support (zero_lt_one.trans hk1) hR] with w hw
  let F (x : ℝ) := Real.log (1+h*x)
  let U (i : ℕ) := ∑ j : Fin (w i).1, F ((w i).2 j)
  have marked (i : ℕ) :
      (∫⁻ x, cutoffJump h (delta n) x ∂pointMeasure (w i)) =
        ∑ j : Fin (w i).1, cutoffJump h (delta n) ((w i).2 j) := by
    unfold pointMeasure
    rw [lintegral_finsetSum_measure]
    simp_rw [lintegral_dirac]
  have hA (i : ℕ) (hi : i∈Finset.range (n+1)) :
      (∫⁻ x, cutoffJump h (delta n) x ∂pointMeasure (w i)) = ENNReal.ofReal (U i) := by
    rw [marked]
    dsimp only [U]
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro j _
      unfold cutoffJump
      apply indicator_of_mem
      exact shell_above_cutoff (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (hw i j)
    · intro j _
      exact Real.log_nonneg (by
        have hx := (delta_pos n).trans (shell_above_cutoff
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (hw i j))
        linarith [mul_nonneg hh hx.le])
  have hB (i : ℕ) (hi : i∉Finset.range (n+1)) :
      (∫⁻ x, cutoffJump h (delta n) x ∂pointMeasure (w i)) = 0 := by
    rw [marked]
    apply Finset.sum_eq_zero
    intro j _
    exact indicator_of_notMem (show (w i).2 j ∉ Ioi (delta n) from
      not_lt_of_ge (shell_below_cutoff (by
        have hnot : n+1 ≤ i := not_lt.mp (fun ht => hi (Finset.mem_range.2 ht))
        omega) (hw i j))) _
  have hnon (i : ℕ) (hi : i∈Finset.range (n+1)) : 0≤U i := by
    unfold U
    apply Finset.sum_nonneg
    intro j _
    have hx := (delta_pos n).trans (shell_above_cutoff
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (hw i j))
    exact Real.log_nonneg (by linarith [mul_nonneg hh hx.le])
  have hsum :
      (∫⁻ x, cutoffJump h (delta n) x ∂shellPointProcess w).toReal =
        ∑ i ∈ Finset.range (n+1), U i := by
    rw [shellPointProcess_lintegral,tsum_eq_sum hB]
    rw [Finset.sum_congr rfl hA,← ENNReal.ofReal_sum_of_nonneg hnon,
      ENNReal.toReal_ofReal (Finset.sum_nonneg hnon)]
  change cutoffLog (shellLog κ R) (shellDrift κ R) h (n+1) w =
    pointCutoffLog κ R h n (shellPointProcess w)
  rw [physical_cutoff_eq_partial hk1 hk2 hR hh n, pointCutoffLog,hsum]
  change (∑ i ∈ Finset.range (n+1), (-(∫ x, h*x ∂shellSeq κ R i) + U i)) =
    (∑ i ∈ Finset.range (n+1), U i) - ∫ x, h*x ∂levyCut κ R (delta n)
  rw [← shellSeq_sum κ R n,integral_finsetSum_measure
      (fun i _ => (shell_linear_integrable hk1 i).const_mul h),Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  ring

end
end RareCutoffCompound
