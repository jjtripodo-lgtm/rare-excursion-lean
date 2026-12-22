module

public import ExcursionLogRemainderFTC
import ExcursionPositiveTonelli
import ExcursionPositivePowerTail
import ExcursionBetaHalfline
import ExcursionBetaIntegrable
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.FunProp

/-! Full nonnegative integration join; no renewal or probability inputs. -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
open ExcursionLogRemainderFTC

namespace ExcursionLogScalingTonelli

noncomputable def signedKernel (m : ℕ) (k y : ℝ) : ℝ :=
  ((-1 : ℝ)^m * remainder m y) * y^(-1-k)

theorem signedKernel_lintegral (m : ℕ) {k : ℝ} (hk : 0 < k)
    (hlo : (m : ℝ) < k) (hhi : k < (m : ℝ)+1) :
    (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (signedKernel m k y)) =
    ENNReal.ofReal ((Real.pi / Real.sin (Real.pi*((m:ℝ)+1-k)))/k) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let f : ℝ → ℝ := fun t => t^m/(1+t)
  let g : ℝ → ℝ := fun y => y^(-1-k)
  let b : ℝ → ℝ := fun t => t^((m:ℝ)-k)/(1+t)/k
  have hfm : Measurable f := by unfold f; fun_prop
  have hgm : Measurable g := by unfold g; fun_prop
  have hpos : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hRow {y : ℝ} (hy : 0 < y) :
      (∫⁻ t in Iio y, ENNReal.ofReal (f t) ∂μ) =
        ENNReal.ofReal ((-1:ℝ)^m * remainder m y) := by
    have hc : ContinuousOn f (Icc 0 y) :=
      (continuous_pow m).continuousOn.div (continuous_const.add continuous_id).continuousOn
        (fun _ ht => (add_pos_of_pos_of_nonneg zero_lt_one ht.1).ne')
    have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume) hy.le).mp
      (hc.intervalIntegrable_of_Icc hy.le)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 y)] f := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      exact div_nonneg (pow_nonneg ht.1.le _) (add_nonneg zero_le_one ht.1.le)
    rw [show μ.restrict (Iio y) = volume.restrict (Ioo 0 y) by
      rw [Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]]
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, ← signed_remainder_eq_Ioo m hy.le]
  have hin : Integrable b μ := by
    have h := ExcursionBetaIntegrable.integrable_halfline_beta
      (x := (m:ℝ)+1-k) (by linarith) (by linarith)
    have he : (m:ℝ)+1-k-1 = (m:ℝ)-k := by ring
    rw [he] at h
    exact h.div_const k
  have hbn : 0 ≤ᵐ[μ] b := by
    filter_upwards [hpos] with t ht
    exact div_nonneg (div_nonneg (Real.rpow_nonneg ht.le _) (add_nonneg zero_le_one ht.le)) hk.le
  calc
    _ = ∫⁻ y, ENNReal.ofReal (g y) * (∫⁻ t in Iio y, ENNReal.ofReal (f t) ∂μ) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hpos] with y hy
      rw [hRow hy, mul_comm, ← ENNReal.ofReal_mul]
      · rfl
      · rw [signed_remainder_eq_Ioo m hy.le]
        apply integral_nonneg_of_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
        exact div_nonneg (pow_nonneg ht.1.le _) (add_nonneg zero_le_one ht.1.le)
    _ = ∫⁻ t, ENNReal.ofReal (f t) * (∫⁻ y in Ioi t, ENNReal.ofReal (g y) ∂μ) ∂μ :=
      ExcursionPositiveTonelli.positive_triangle_swap _ _ hfm.ennreal_ofReal hgm.ennreal_ofReal
    _ = ∫⁻ t, ENNReal.ofReal (b t) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hpos] with t ht
      rw [ExcursionPositivePowerTail.power_tail_lintegral hk ht, ← ENNReal.ofReal_mul
        (div_nonneg (pow_nonneg ht.le _) (add_nonneg zero_le_one ht.le))]
      congr 1
      unfold b
      rw [← Real.rpow_natCast]
      calc
        _ = (t^(m:ℝ) * t^(-k))/(1+t)/k := by ring
        _ = _ := by rw [← Real.rpow_add ht, sub_eq_add_neg]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hin hbn]
      unfold b μ
      have hBeta := ExcursionBetaHalfline.ofReal_halfline_integral
        (by linarith : 0 < (m:ℝ)+1-k) (by linarith : (m:ℝ)+1-k < 1)
      have hBetaR : (∫ t in Ioi (0:ℝ), t^((m:ℝ)+1-k-1)/(1+t)) =
          Real.pi / Real.sin (Real.pi*((m:ℝ)+1-k)) := by
        apply Complex.ofReal_injective
        push_cast
        simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_natCast,
          Complex.ofReal_one] using hBeta
      rw [integral_div, ← show (m:ℝ)+1-k-1 = (m:ℝ)-k by ring, hBetaR]

private theorem polynomial_measurable (m : ℕ) :
    Measurable (fun y => polynomial y m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    change Measurable (fun y : ℝ =>
      polynomial y m + (-1 : ℝ)^m * (y^(m+1) / ((m+1:ℕ):ℝ)))
    exact ih.add (measurable_const.mul ((measurable_id.pow_const _).div_const _))

/-- Absolute integrability and the signed coefficient, following directly from
the finite nonnegative Tonelli mass. -/
theorem log_remainder_scaling_value (m : ℕ) {k : ℝ} (hk : 0 < k)
    (hlo : (m : ℝ) < k) (hhi : k < (m : ℝ)+1) :
    IntegrableOn (fun y : ℝ => remainder m y * y^(-1-k)) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), remainder m y * y^(-1-k)) =
      Real.pi/(k * Real.sin (Real.pi*k)) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let e : ℝ := (-1 : ℝ)^m
  let F : ℝ → ℝ := fun y => remainder m y * y^(-1-k)
  have hMeas : Measurable F := by
    unfold F remainder
    exact ((Real.measurable_log.comp (measurable_const.add measurable_id)).sub
      (polynomial_measurable m)).mul (by fun_prop)
  have hEm : Measurable (signedKernel m k) := by
    have heq : signedKernel m k = fun y => e * F y := by
      funext y
      simp only [signedKernel, e, F, mul_assoc]
    rw [heq]
    exact measurable_const.mul hMeas
  have hN : 0 ≤ᵐ[μ] signedKernel m k := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    unfold signedKernel
    rw [signed_remainder_eq_Ioo m hy'.le]
    refine mul_nonneg (integral_nonneg_of_ae ?_) (Real.rpow_nonneg hy'.le _)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact div_nonneg (pow_nonneg ht.1.le _) (add_nonneg zero_le_one ht.1.le)
  have hL := signedKernel_lintegral m hk hlo hhi
  have hin : Integrable (signedKernel m k) μ := by
    refine ⟨hEm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hN).mpr ?_⟩
    change (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (signedKernel m k y)) < ⊤
    rw [hL]
    exact ENNReal.ofReal_lt_top
  have he : e*e = 1 := by
    unfold e
    rw [← mul_pow]
    norm_num
  have heF : F = fun y => e * signedKernel m k y := by
    funext y
    unfold F signedKernel
    change _ = e * ((e*remainder m y)*y^(-1-k))
    rw [← mul_assoc e (e*remainder m y), ← mul_assoc e e, he, one_mul]
  have hAngleL : 0 < Real.pi*((m:ℝ)+1-k) := mul_pos Real.pi_pos (by linarith)
  have hAngleR : Real.pi*((m:ℝ)+1-k) < Real.pi :=
    mul_lt_of_lt_one_right Real.pi_pos (by linarith)
  have hSinPos := Real.sin_pos_of_pos_of_lt_pi hAngleL hAngleR
  have hI : (∫ y, signedKernel m k y ∂μ) =
      (Real.pi / Real.sin (Real.pi*((m:ℝ)+1-k)))/k := by
    rw [integral_eq_lintegral_of_nonneg_ae hN hEm.aestronglyMeasurable, hL,
      ENNReal.toReal_ofReal (div_nonneg (div_nonneg Real.pi_pos.le hSinPos.le) hk.le)]
  change Integrable F μ ∧ (∫ y, F y ∂μ) = _
  rw [heF]
  refine ⟨hin.const_mul _, ?_⟩
  rw [integral_const_mul, hI]
  have hS := ExcursionBetaReflection.reflection_sign m k
  have hSin : Real.sin (Real.pi*k) ≠ 0 := by
    intro hz
    rw [hS, hz, mul_zero] at hSinPos
    exact (lt_irrefl 0) hSinPos
  have heN : e ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hS]
  change e * (Real.pi/(e*Real.sin (Real.pi*k))/k) = _
  field_simp [heN, hk.ne', hSin]

end ExcursionLogScalingTonelli
