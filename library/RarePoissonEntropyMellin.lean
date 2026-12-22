module

public import ExcursionMellinChange
public import ExcursionLogScalingTonelli

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace RarePoissonEntropyMellin

/-- The exact signed Mellin calculation needed to compare the entropy rate
with the compensated jump law. This does not assume or assert Le Cam convergence. -/
theorem compensated_jump_integral {k h : ℝ} (hk1 : 1 < k) (hk2 : k < 2) (hh : 0 ≤ h) :
    IntegrableOn (fun y : ℝ => (h*y-Real.log (1+h*y))*y^(-1-k)) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), (h*y-Real.log (1+h*y))*y^(-1-k)) =
      -(h^k)*(Real.pi/(k*Real.sin (Real.pi*k))) := by
  let f := ExcursionLogRemainderFTC.remainder 1
  have hk : 0 < k := zero_lt_one.trans hk1
  have h0 : f 0 = 0 := by simp [f,ExcursionLogRemainderFTC.remainder,ExcursionLogRemainderFTC.polynomial]
  have hM := ExcursionLogScalingTonelli.log_remainder_scaling_value 1 hk
    (by simpa using hk1) (by norm_num; exact hk2)
  have hB := ExcursionMellinScale.integrable_scale f hh k h0 hM.1
  have hV := ExcursionMellinScale.scale_zero f h0 hh hk
  have he (y : ℝ) : (h*y-Real.log (1+h*y))*y^(-1-k) = -(f (h*y)*y^(-1-k)) := by
    unfold f ExcursionLogRemainderFTC.remainder
    simp [ExcursionLogRemainderFTC.polynomial]
    ring
  simp_rw [he]
  exact ⟨hB.neg, by rw [integral_neg,hV,hM.2,neg_mul]⟩

theorem calibrated_jump_integral {k h c Δ M τ : ℝ} (hk1 : 1 < k) (hk2 : k < 2) (hh : 0 ≤ h) :
    (∫ y in Ioi (0:ℝ),
      (τ*c^k*Δ^2/M) * ((h*y-Real.log (1+h*y))*y^(-1-k))) =
    τ*h^k * (-(Real.pi/Real.sin (Real.pi*k))*c^k*Δ^2/(k*M)) := by
  rw [integral_const_mul, (compensated_jump_integral hk1 hk2 hh).2]
  ring

end RarePoissonEntropyMellin
end
