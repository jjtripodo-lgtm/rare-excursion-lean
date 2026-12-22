module

public import RareRawTerminalJoin
public import RareRawForcedIntegral
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace RareRawStationaryJoin
open RareRawRN RarePhysicalMultiplier RareStationaryAverage ExcursionCoupling
variable {Y : Type*} [MeasurableSpace Y]

theorem real_transition (a q : ℝ) (μ ν : Measure Y) (y : Y) (x : ℝ) (ha : a < 1) :
    RareRawForced.update a q ((ν.rnDeriv μ y).toReal) x =
      stepWord (multiplier a q μ ν) (RareRawHMM.parameter a q) (x,y) := by
  unfold RareRawForced.update stepWord multiplier
  congr 1
  field_simp

theorem terminalWord_eq_raw (a q : ℝ) (μ ν : Measure Y) (ha : a < 1) (n : ℕ) (x : ℝ)
    (w : Word Y n) :
    terminalWord (multiplier a q μ ν) (RareRawHMM.parameter a q) n (x,w) =
      RareRawForced.terminalOdds a q x (ratios (fun y => (ν.rnDeriv μ y).toReal) n w) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rcases w with ⟨y,w⟩
    simp only [terminalWord, ratios, RareRawForced.terminalOdds, List.foldl_cons]
    rw [real_transition a q μ ν y x ha]
    exact ih _ w

theorem raw_runLog_nonneg (a q : ℝ) (μ ν : Measure Y) (ha : a < 1) (hq : 0 ≤ q)
    {n : ℕ} (x : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ RareRawHMM.parameter a q) (w : Word Y n) :
    0 ≤ RareRawForced.runLog a q x (ratios (fun y => (ν.rnDeriv μ y).toReal) n w) := by
  induction n generalizing x with
  | zero => simp [ratios,RareRawForced.runLog]
  | succ n ih =>
    rcases w with ⟨y,w⟩
    simp only [ratios, RareRawForced.runLog, real_transition a q μ ν y x ha]
    have hy := stepWord_nonneg (multiplier a q μ ν)
      (multiplier_nonnegative a q μ ν ha hq) ht hx y
    exact add_nonneg (Real.log_nonneg (by linarith)) (ih _ hy w)

theorem traj_eq_raw (a q : ℝ) (μ ν : Measure Y) (ha : a < 1) (hq : 0 ≤ q)
    {n : ℕ} (x : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ RareRawHMM.parameter a q) (w : Word Y n) :
    traj (stepWord (multiplier a q μ ν) (RareRawHMM.parameter a q)) logWord n (x,w) =
      ENNReal.ofReal
        (RareRawForced.runLog a q x (ratios (fun y => (ν.rnDeriv μ y).toReal) n w)) := by
  induction n generalizing x with
  | zero => simp [traj,ratios,RareRawForced.runLog]
  | succ n ih =>
    rcases w with ⟨y,w⟩
    simp only [traj, ratios, RareRawForced.runLog, logWord, real_transition a q μ ν y x ha]
    have hy := stepWord_nonneg (multiplier a q μ ν)
      (multiplier_nonnegative a q μ ν ha hq) ht hx y
    rw [ih _ hy w, ENNReal.ofReal_add (show 0 ≤ Real.log (1+x) by
      exact Real.log_nonneg (by linarith)) (raw_runLog_nonneg a q μ ν ha hq _ hy ht w)]

theorem deterministic_log_summability {R S : ℕ → ℝ} (c b ell B C : ℝ)
    (hB : ∀ n, |R n - (n:ℝ)*ell| ≤ B) (hS : ∀ n, 0 ≤ S n ∧ S n ≤ C) :
    Tendsto (fun n : ℕ => (-(c + (n:ℝ)*b + R n + S n)) / (n:ℝ))
      atTop (𝓝 (-b-ell)) := by
  have hbase : Tendsto (fun n : ℕ => (|c| + B + C)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) _ hbase
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hfield :
      (-(c + (n:ℝ)*b + R n + S n)) / (n:ℝ) - (-b-ell) =
        -(c + (R n - (n:ℝ)*ell) + S n)/(n:ℝ) := by field_simp; ring
  rw [hfield, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hn'.le]
  apply div_le_div_of_nonneg_right _ hn'.le
  calc
    _ ≤ |c + (R n - (n:ℝ)*ell)| + |S n| := abs_add_le _ _
    _ ≤ (|c| + B) + C := add_le_add
      ((abs_add_le _ _).trans (add_le_add_right (hB n) _))
      (by rw [abs_of_nonneg (hS n).1]; exact (hS n).2)

end RareRawStationaryJoin
