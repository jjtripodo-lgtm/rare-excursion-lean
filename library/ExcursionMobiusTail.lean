module

public import ExcursionPositivePowerTail

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace ExcursionMobiusTail
theorem mobius_tail_mass {q s k x : ℝ} (hs : 0 ≤ s)
    (hk : 0 < k) (hx : 0 < x) :
    (∫⁻ y in Ioi (0:ℝ), if x < q*y/(1+s*y) then ENNReal.ofReal (y^(-1-k)) else 0) =
      ENNReal.ofReal (x^(-k) * (max (q-x*s) 0)^k / k) := by
  let d := q-x*s
  have hcond (y : ℝ) (hy : 0 < y) : x < q*y/(1+s*y) ↔ x < d*y := by
    rw [lt_div_iff₀ (by positivity : 0 < 1+s*y)]
    dsimp only [d]
    constructor <;> intro h <;> nlinarith
  by_cases hd : 0 < d
  · have hx' : 0 < x/d := div_pos hx hd
    have he : (fun y => if x < q*y/(1+s*y) then ENNReal.ofReal (y^(-1-k)) else 0) =ᵐ[volume.restrict (Ioi (0:ℝ))]
        (Ioi (x/d)).indicator (fun y => ENNReal.ofReal (y^(-1-k))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hh : x < q*y/(1+s*y) ↔ x/d < y :=
        (hcond y hy).trans (by rw [div_lt_iff₀ hd,mul_comm])
      simp only [indicator,mem_Ioi,hh]
    rw [lintegral_congr_ae he,lintegral_indicator measurableSet_Ioi,
      ExcursionPositivePowerTail.power_tail_lintegral hk hx', max_eq_left hd.le]
    congr 1
    rw [Real.div_rpow hx.le hd.le, Real.rpow_neg hd.le,div_inv_eq_mul]
  · have hz : (fun y => if x < q*y/(1+s*y) then ENNReal.ofReal (y^(-1-k)) else 0) =ᵐ[volume.restrict (Ioi (0:ℝ))]
        (fun _ => 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      simp only [ite_eq_right (fun h => (hx.trans ((hcond y hy).mp h)).not_ge
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hd) (le_of_lt hy)))]
    rw [lintegral_congr_ae hz,max_eq_right (le_of_not_gt hd)]
    simp [Real.zero_rpow hk.ne']
end ExcursionMobiusTail
