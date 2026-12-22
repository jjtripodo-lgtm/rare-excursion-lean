module

public import RareActualShellCutoff
public import RareActualBlockCharacteristic
public import RareCompactExperiment

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology RealInnerProductSpace
namespace RareCutoffCompound
noncomputable section

open RareCommonLikelihood RareL2Char RareBlockCharacteristic

theorem shell_projection_at_site {k : ℕ} (ν : Measure ℝ) (h u : Fin k → ℝ)
    (w : CountMarks ℝ) :
    (∑ j : Fin k, u j*jumpObserve ν (fun x => Real.log (1+h j*x)) (h j) w) =
      jumpObserve ν (phase u h) (∑ j : Fin k, u j*h j) w := by
  change (∑ j : Fin k, u j*tapeObserve (-(∫ x, h j*x ∂ν))
    (fun x => Real.log (1+h j*x)) w) = _
  rw [projection_observe]
  have hb (j : Fin k) : (∫ x, h j*x ∂ν) = h j*(∫ x : ℝ, x ∂ν) := integral_const_mul _ _
  have hh : (∑ j : Fin k, u j * -(∫ x, h j*x ∂ν)) =
      -(∫ x : ℝ, (∑ j : Fin k, u j*h j)*x ∂ν) := by
    simp_rw [hb]
    rw [integral_const_mul,Finset.sum_mul,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hh]
  rfl

theorem project_physical_cutoff_to_shell_sum {k : ℕ} {κ R : ℝ}
    (hκ : 1 < κ) (hκ2 : κ < 2) (hR : 0 < R)
    (h u : Fin k → ℝ) (hh : ∀ j, 0 ≤ h j) (n : ℕ)
    (w : ℕ → CountMarks ℝ) :
    (∑ j : Fin k, u j * cutoffLog (shellLog κ R) (shellDrift κ R) (h j) (n+1) w) =
      ∑ i ∈ Finset.range (n+1), jumpObserve (shellSeq κ R i) (phase u h)
        (∑ j : Fin k, u j*h j) (w i) := by
  calc
    _ = ∑ j : Fin k, u j * ∑ i ∈ Finset.range (n+1),
        jumpObserve (shellSeq κ R i) (fun x => Real.log (1+h j*x)) (h j) (w i) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [congrFun (physical_cutoff_eq_partial hκ hκ2 hR (hh j) n) w]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => shell_projection_at_site (shellSeq κ R i) h u (w i)

theorem jumpKernel_phase_eq_test {k : ℕ} (h u : Fin k → ℝ) (x : ℝ) :
    jumpKernel (phase u h) (∑ j : Fin k, u j*h j) 1 x = test u h x := by
  have hph : phase₁ u h 0 = ∑ j : Fin k, u j*h j := by simp [phase₁]
  unfold jumpKernel test osc
  rw [hph]
  simp only [one_mul,mul_comm _ Complex.I,mul_comm x (∑ j : Fin k, u j*h j)]

theorem physical_grid_scalar_cutoff {k : ℕ} {κ R : ℝ}
    (hκ : 1 < κ) (hκ2 : κ < 2) (hR : 0 < R)
    (h u : Fin k → ℝ) (hh : ∀ j, 0 ≤ h j) (n : ℕ) :
    charFun ((Measure.infinitePi (shellTape κ R)).map (fun w => ∑ j : Fin k,
      u j * cutoffLog (shellLog κ R) (shellDrift κ R) (h j) (n+1) w)) 1 =
      Complex.exp (∫ x, test u h x ∂levyCut κ R (delta n)) := by
  let F := phase u h
  let c := ∑ j : Fin k, u j*h j
  have mF : Measurable F :=
    Finset.measurable_sum (Finset.univ : Finset (Fin k))
      (fun j _ => measurable_const.mul ((measurable_const.add
        (measurable_const.mul measurable_id)).log))
  have he := funext (project_physical_cutoff_to_shell_sum hκ hκ2 hR h u hh n)
  rw [he]
  change charFun ((shellTapeProduct κ R).map (fun w => ∑ i ∈ Finset.range (n+1),
    jumpObserve (shellSeq κ R i) F c (w i))) 1 = _
  rw [finite_shell_observation_law hκ hR F mF c n]
  have hκ0 : 0 < κ := by linarith
  have := levyCut_finite hκ0 hR.le (delta_pos n)
  rw [jumpCutLaw_characteristic _ (levyCut_nonzero hκ0 hR (delta_pos n)) F mF c 1
    (cutoff_linear_integrable hκ (delta_pos n))]
  change Complex.exp (∫ x, jumpKernel (phase u h) (∑ j : Fin k, u j*h j) 1 x
    ∂levyCut κ R (delta n)) = _
  simp_rw [jumpKernel_phase_eq_test]

theorem physical_grid_cutoff {k : ℕ} {κ R : ℝ}
    (hκ : 1 < κ) (hκ2 : κ < 2) (hR : 0 < R)
    (h : Fin k → ℝ) (hh : ∀ j, 0 ≤ h j) (t : RareL2Char.Grid k) (n : ℕ) :
    charFun ((Measure.infinitePi (shellTape κ R)).map (fun w => WithLp.toLp 2 (fun j =>
      cutoffLog (shellLog κ R) (shellDrift κ R) (h j) (n+1) w))) t =
      Complex.exp (∫ x, test t.ofLp h x ∂levyCut κ R (delta n)) := by
  let P := Measure.infinitePi (shellTape κ R)
  let U := fun (w : ℕ → CountMarks ℝ) => WithLp.toLp 2 (fun j =>
    cutoffLog (shellLog κ R) (shellDrift κ R) (h j) (n+1) w)
  have mCut (j : Fin k) : Measurable (cutoffLog (shellLog κ R) (shellDrift κ R) (h j) (n+1)) :=
    (Finset.measurable_sum _ (fun i _ => (shellLog_measurable κ R (h j) i).comp
      (measurable_pi_apply i))).add measurable_const
  have mU : Measurable U :=
    (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable.comp (Measurable.of_eval mCut)
  change charFun (P.map U) t = _
  rw [grid_char_eq_projection P U mU.aemeasurable t]
  have he : (fun w => inner ℝ (U w) t) = (fun w => ∑ j : Fin k,
      t.ofLp j * cutoffLog (shellLog κ R) (shellDrift κ R) (h j) (n+1) w) := by
    funext w
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp [U]
  rw [he]
  exact physical_grid_scalar_cutoff hκ hκ2 hR h t.ofLp hh n

end
end RareCutoffCompound
