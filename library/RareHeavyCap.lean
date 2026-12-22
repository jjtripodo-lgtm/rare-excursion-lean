module

public import RareVectorTailTest
public import ExcursionTruncation

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RareHeavyCap

theorem cap_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hZ : Measurable Z) (hZ0 : ∀ᵐ w ∂μ, 0 ≤ Z w)
    {k K a : ℝ} (hk1 : 1 < k) (hk2 : k < 2) (hK : 0 ≤ K) (ha : 0 < a)
    (hB : ∀ x > 0, (μ {w | x < Z w}).toReal ≤ K*x^(-k)) :
    Integrable (fun w => (a*Z w)*min 1 (a*Z w)) μ ∧
    a^(-k)*(∫ w, (a*Z w)*min 1 (a*Z w) ∂μ) ≤ K*(2/(2-k)+k/(k-1)) := by
  let U (w : Ω) := a*Z w
  have mU : Measurable U := measurable_const.mul hZ
  have nU : ∀ᵐ w ∂μ, 0 ≤ U w := hZ0.mono fun _ hx => mul_nonneg ha.le hx
  have ht (x : ℝ) (hx : 0 < x) : μ {w | x < U w} ≤
      ENNReal.ofReal ((K*a^k)*x^(-k)) := by
    have hscale := RareVectorTailTest.affine_scaled_tail_cap μ Z hB ha hx
    have hapos : 0 < a^(-k) := Real.rpow_pos_of_pos ha _
    have hm := mul_le_mul_of_nonneg_left hscale (Real.rpow_nonneg ha.le k)
    rw [←mul_assoc, ←Real.rpow_add ha,add_neg_cancel,Real.rpow_zero,one_mul] at hm
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_le_ofReal_iff
      (by positivity)]
    simpa [U,mul_left_comm,mul_assoc] using hm
  obtain ⟨⟨hL,hLb⟩,⟨hH,hHb⟩⟩ := ExcursionTruncation.two_sided μ U mU
    (zero_lt_one : (0:ℝ)<1) hk1 hk2 (mul_nonneg hK (Real.rpow_nonneg ha.le _))
    (zero_lt_one : (0:ℝ)<1) (zero_lt_one : (0:ℝ)<1) nU ht
  have heq : (fun w => (U w)*min 1 (U w)) =ᵐ[μ]
      (fun w => if U w ≤ 1 then U w^(2:ℝ) else 0) +
      (fun w => if 1 < U w then U w^(1:ℝ) else 0) := by
    filter_upwards [nU] with w _
    change U w * min 1 (U w) =
      (if U w ≤ 1 then U w^(2:ℝ) else 0)+(if 1 < U w then U w^(1:ℝ) else 0)
    rcases le_or_gt (U w) 1 with hn | hn
    · rw [min_eq_right hn,ite_eq_left hn,ite_eq_right (not_lt_of_ge hn),add_zero,Real.rpow_two,pow_two]
    · rw [min_eq_left hn.le,ite_eq_right hn.not_ge,ite_eq_left hn,zero_add,Real.rpow_one,mul_one]
  refine ⟨(hL.add hH).congr heq.symm,?_⟩
  change a^(-k)*(∫ w, U w * min 1 (U w) ∂μ) ≤ _
  rw [integral_congr_ae heq]
  simp only [Pi.add_apply]
  rw [integral_add hL hH]
  simp only [Real.one_rpow, mul_one] at hLb hHb
  calc
    _ ≤ a^(-k)*(K*a^k*2/(2-k)+(K*a^k*k/(k-1))) :=
      mul_le_mul_of_nonneg_left (add_le_add hLb hHb) (Real.rpow_nonneg ha.le _)
    _ = _ := by
      have hn : a^(-k)*a^k = 1 := by rw [←Real.rpow_add ha,neg_add_cancel,Real.rpow_zero]
      calc
        _ = (a^(-k)*a^k)*(K*(2/(2-k)+k/(k-1))) := by ring
        _ = _ := by rw [hn,one_mul]

end RareHeavyCap
end
