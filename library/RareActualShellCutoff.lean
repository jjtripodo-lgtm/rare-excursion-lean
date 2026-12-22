module

public import RareShellActualProjection
public import RarePoissonShellInputs

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology RealInnerProductSpace
namespace RareCutoffCompound
noncomputable section

theorem physical_cutoff_eq_partial {κ R h : ℝ} (hκ : 1 < κ) (hκ2 : κ < 2) (hR : 0 < R)
    (hh : 0 ≤ h) (n : ℕ) :
    RareCommonLikelihood.cutoffLog (shellLog κ R) (shellDrift κ R) h (n+1) =
      fun w => ∑ i ∈ Finset.range (n+1),
        jumpObserve (shellSeq κ R i) (fun x => Real.log (1+h*x)) h (w i) := by
  let F := fun x : ℝ => Real.log (1+h*x)
  have mF : Measurable F := by dsimp [F]; fun_prop
  have hκ0 : 0 < κ := by linarith
  have hiF (i : ℕ) : Integrable F (shellSeq κ R i) := by
    have := shellSeq_finite hκ0 hR.le i
    have hc : shellSeq κ R i ≤ RarePoissonIntensity.intensity κ R := by
      rw [← shellSeq_sum_measure κ R]
      exact Measure.le_sum (shellSeq κ R) i
    exact ((memLp_two_iff_integrable_sq mF.aestronglyMeasurable).2
      ((RareJumpMoment.log_sq_integrable hκ hκ2 hR.le hh).mono_measure hc)).integrable one_le_two
  have hiX (i : ℕ) : Integrable (fun x : ℝ => h*x) (shellSeq κ R i) :=
    (shell_linear_integrable hκ i).const_mul h
  have hI (i : ℕ) (_ : i ∈ Finset.range (n+1)) :
      Integrable (fun x => F x-h*x) (shellSeq κ R i) := (hiF i).sub (hiX i)
  have hDrift : shellDrift κ R h (n+1) =
      (∑ i ∈ Finset.range (n+1), ∫ x, F x ∂shellSeq κ R i) -
      (∑ i ∈ Finset.range (n+1), ∫ x, h*x ∂shellSeq κ R i) := by
    change (∫ x, F x-h*x ∂levyCut κ R (delta n)) = _
    rw [← shellSeq_sum κ R n,integral_finsetSum_measure hI]
    simp_rw [fun i => integral_sub (hiF i) (hiX i),Finset.sum_sub_distrib]
  funext w
  unfold RareCommonLikelihood.cutoffLog
  rw [hDrift]
  simp only [shellLog,centeredTape,jumpObserve,tapeObserve,Finset.sum_add_distrib,
    Finset.sum_neg_distrib,F]
  ring

theorem physical_cutoff_law {κ R h : ℝ} (hκ : 1 < κ) (hκ2 : κ < 2) (hR : 0 < R)
    (hh : 0 ≤ h) (n : ℕ) :
    (Measure.infinitePi (shellTape κ R)).map
      (RareCommonLikelihood.cutoffLog (shellLog κ R) (shellDrift κ R) h (n+1)) =
        levyLogLaw κ R h (delta n) := by
  rw [physical_cutoff_eq_partial hκ hκ2 hR hh n]
  change (shellTapeProduct κ R).map (fun w => ∑ i ∈ Finset.range (n+1),
        jumpObserve (shellSeq κ R i) (fun x => Real.log (1+h*x)) h (w i)) =
    jumpCutLaw (levyCut κ R (delta n)) (fun x => Real.log (1+h*x)) h
  exact finite_shell_observation_law hκ hR _ (by fun_prop) h n

end
end RareCutoffCompound
