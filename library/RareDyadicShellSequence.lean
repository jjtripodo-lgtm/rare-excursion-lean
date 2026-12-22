module

public import RareDyadicShellMeasure

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace RareCutoffCompound
noncomputable section
def delta (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem delta_pos (n : ℕ) : 0 < delta n := by unfold delta; positivity

theorem delta_succ_lt (n : ℕ) : delta (n+1) < delta n := by
  unfold delta
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast
  linarith

/-- The upper tail is the first shell; all later shells are disjoint bounded
bands, with finite partial sums exactly the physical lower cutoff. -/
def shellSeq (κ R : ℝ) : ℕ → Measure ℝ
  | 0 => levyCut κ R (delta 0)
  | n+1 => shell κ R (delta (n+1)) (delta n)

theorem shellSeq_finite {κ R : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) (n : ℕ) :
    IsFiniteMeasure (shellSeq κ R n) := by
  cases n with
  | zero => exact levyCut_finite hκ hR (delta_pos _)
  | succ n => exact shell_finite hκ hR (delta_pos _)

theorem shellSeq_nonzero {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (n : ℕ) :
    shellSeq κ R n univ ≠ 0 := by
  cases n with
  | zero => exact levyCut_nonzero hκ hR (delta_pos _)
  | succ n => exact shell_nonzero hκ hR (delta_pos _) (delta_succ_lt _)

theorem shellSeq_sum (κ R : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), shellSeq κ R i) = levyCut κ R (delta n) := by
  induction n with
  | zero => simp [shellSeq]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,shellSeq,
      cutoff_split (κ := κ) (R := R) (delta_succ_lt n).le, add_comm]

end
end RareCutoffCompound
