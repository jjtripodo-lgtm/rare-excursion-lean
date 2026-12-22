module

public import RareCenteredShell
public import RareCountableShells
public import RarePoissonDrift
public import RareCommonLikelihood

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RareCutoffCompound
noncomputable section

def shellTape (κ R : ℝ) (i : ℕ) : Measure (CountMarks ℝ) :=
  tapeLaw ((shellSeq κ R i).real univ) (normalization (shellSeq κ R i))

theorem shellTape_prob {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (i : ℕ) :
    IsProbabilityMeasure (shellTape κ R i) := by
  have := shellSeq_finite hκ hR.le i
  have := normalization_probability (shellSeq κ R i) (shellSeq_nonzero hκ hR i)
  exact tapeLaw_probability _ ENNReal.toReal_nonneg _

def shellLog (κ R h : ℝ) (i : ℕ) : CountMarks ℝ → ℝ :=
  centeredTape (shellSeq κ R i) (fun x => Real.log (1+h*x))

theorem shellLog_measurable (κ R h : ℝ) (i : ℕ) : Measurable (shellLog κ R h i) := by
  unfold shellLog centeredTape
  exact sum_marks_measurable _ _ ((measurable_const.add
    (measurable_const.mul measurable_id)).log)

theorem shellLog_moments {κ R h : ℝ} (hk1 : 1 < κ) (hk2 : κ < 2)
    (hR : 0 < R) (hh : 0 ≤ h) (i : ℕ) :
    MemLp (shellLog κ R h i) 2 (shellTape κ R i) ∧
    (∫ w, shellLog κ R h i w ∂shellTape κ R i) = 0 ∧
    (∫ w, shellLog κ R h i w ^ 2 ∂shellTape κ R i) =
      ∫ x, Real.log (1+h*x)^2 ∂shellSeq κ R i := by
  have hκ : 0 < κ := zero_lt_one.trans hk1
  have := shellSeq_finite hκ hR.le i
  have hc : shellSeq κ R i ≤ RarePoissonIntensity.intensity κ R := by
    cases i with
    | zero => exact Measure.restrict_le_self
    | succ i => exact Measure.restrict_le_self
  let f (x : ℝ) := Real.log (1+h*x)
  have hf : Measurable f := (measurable_const.add (measurable_const.mul measurable_id)).log
  have hSq : Integrable (fun x => (f x)^2) (shellSeq κ R i) :=
    (RareJumpMoment.log_sq_integrable hk1 hk2 hR.le hh).mono_measure hc
  exact normalized_centered_tape (shellSeq κ R i) (shellSeq_nonzero hκ hR i) f hf
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hSq)

theorem shellLog_summable {κ R h : ℝ} (hk1 : 1 < κ) (hk2 : κ < 2)
    (hR : 0 < R) (hh : 0 ≤ h) :
    Summable (fun i => ∫ w, (shellLog κ R h i w)^2 ∂shellTape κ R i) := by
  simp_rw [(shellLog_moments hk1 hk2 hR hh _).2.2]
  exact (shell_log_sq_sums hk1 hk2 hR.le hh).summable

def shellDrift (κ R h : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => ∫ x, logDrift h x ∂levyCut κ R (delta n)

theorem shellDrift_tendsto {κ R h : ℝ} (hk1 : 1 < κ) (hk2 : κ < 2)
    (hR : 0 ≤ R) (hh : 0 ≤ h) :
    Tendsto (shellDrift κ R h) atTop
      (𝓝 (∫ x, logDrift h x ∂RarePoissonIntensity.intensity κ R)) := by
  apply (tendsto_add_atTop_iff_nat 1).1
  exact (cutoff_logDrift_tendsto hk1 hk2 hR hh).comp delta_tendsto

end
end RareCutoffCompound
