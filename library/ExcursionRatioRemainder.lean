module

public import ExcursionUniformRemainder
public import ExcursionAnalyticB
public import ExcursionBetaIntegrable
public import ExcursionMellinChange

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace ExcursionRatioRemainder
open ExcursionTaylorBridge
open ExcursionUniformRemainder

def ratio (j : ℕ) (y : ℝ) : ℝ := (y/(1+y))^j
def rem (m j : ℕ) (y : ℝ) : ℝ := ratio j y - ExcursionAnalyticB.P (ratio j) m y

theorem near (m j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Icc (0:ℝ) 1, |rem m j y| ≤ C*y^(m+1) := by
  have hs : ContDiffOn ℝ ⊤ (ratio j) (Ioi (-1:ℝ)) := by
    apply ContDiffOn.pow
    exact contDiff_id.contDiffOn.div ((contDiff_const.add contDiff_id).contDiffOn)
      (fun y hy => by linarith [show -1 < y from hy])
  let g := rem m j
  have hp : ContDiff ℝ ⊤ (ExcursionAnalyticB.P (ratio j) m) := by
    unfold ExcursionAnalyticB.P
    exact ContDiff.sum (fun i _ => contDiff_const.mul (contDiff_id.pow i))
  have hg : ContDiffOn ℝ ⊤ g (Ioi (-1:ℝ)) := hs.sub hp.contDiffOn
  have h0 (l : ℕ) (hl : l < m+1) : iteratedDeriv l g 0 = 0 := by
    have hS := (hs.contDiffAt (Ioi_mem_nhds (a := (-1:ℝ)) (by norm_num : -1 < (0:ℝ)))).of_le
      (show (l : WithTop ℕ∞) ≤ ⊤ from le_top)
    have hP := (hp.of_le (show (l : WithTop ℕ∞) ≤ ⊤ from le_top)).contDiffAt (x := (0:ℝ))
    change iteratedDeriv l (fun y => ratio j y - ExcursionAnalyticB.P (ratio j) m y) 0 = 0
    rw [iteratedDeriv_fun_sub hS hP]
    have H : jet (ExcursionAnalyticB.P (ratio j) m) l = jet (ratio j) l := by
      unfold ExcursionAnalyticB.P
      rw [jet_sum (Finset.range (m+1)) (fun i (t:ℝ) => jet (ratio j) i*t^i) l
        (fun _ _ => contDiffAt_const.mul ((contDiff_id.pow _).contDiffAt))]
      have e (i : ℕ) : jet (fun y => jet (ratio j) i*y^i) l =
          jet (ratio j) i * (if l=i then 1 else 0) := by
        unfold jet
        rw [iteratedDeriv_const_mul_field, mul_div_assoc,iteratedDeriv_fun_pow_zero]
        split_ifs with h
        · subst i
          simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)]
        · simp
      simp_rw [e]
      rw [Finset.sum_eq_single l]
      · simp
      · intro b hb hbl
        simp [Ne.symm hbl]
      · intro hm
        exact False.elim (hm (Finset.mem_range.mpr hl))
    unfold jet at H
    have hfac : (l.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    exact sub_eq_zero.mpr ((div_left_inj₀ hfac).mp H.symm)
  obtain ⟨C,hC,hB⟩ := compact_deriv_bound (m+1) hg
  have h := repeated_mvt (m+1) (fun l => iteratedDeriv l g) C hC
    (fun l _ y hy => strip_hasDeriv l hg (by linarith [hy.1])) h0 hB
  exact ⟨C,hC,by simpa only [iteratedDeriv_zero,g] using h⟩

theorem far (m j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y → |rem m j y| ≤ C * y^m := by
  let S : ℝ := ∑ i ∈ Finset.range (m+1), |jet (ratio j) i|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨1+S,by linarith,fun y hy => ?_⟩
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hR0 : 0 ≤ ratio j y := pow_nonneg (by positivity) j
  have hR1 : ratio j y ≤ 1 := pow_le_one₀ (by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity))
  have hP : |ExcursionAnalyticB.P (ratio j) m y| ≤ S * y^m := by
    unfold ExcursionAnalyticB.P S
    rw [Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul,abs_of_nonneg (pow_nonneg hy0 _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (abs_nonneg _)
  have hpow : 1 ≤ y^m := one_le_pow₀ hy
  unfold rem
  calc
    _ ≤ |ratio j y| + |ExcursionAnalyticB.P (ratio j) m y| := abs_sub _ _
    _ ≤ y^m + S*y^m := add_le_add ((abs_of_nonneg hR0).trans_le (hR1.trans hpow)) hP
    _ = _ := by ring

theorem kernel_bounds (m j : ℕ) {k : ℝ} (hlo : (m:ℝ) < k) (hhi : k < (m:ℝ)+1) :
    IntegrableOn (fun y : ℝ => rem m j y*y^(-1-k)) (Ioi 0) ∧
      ∃ C ≥ 0, ∀ y ≥ 0, |rem m j y| ≤ C*y^k := by
  obtain ⟨A,hA,hAn⟩ := near m j
  obtain ⟨B,hB,hBn⟩ := far m j
  let C := max A B
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  have hk : 0 < k := (Nat.cast_nonneg m).trans_lt hlo
  have hN (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : |rem m j y| ≤ C*y^(m+1) :=
    (hAn y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hy.1 _))
  have hF (y : ℝ) (hy : 1 ≤ y) : |rem m j y| ≤ C*y^m :=
    (hBn y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (zero_le_one.trans hy) _))
  refine ⟨?_,C,hC,fun y hy => ?_⟩
  · have mR : Measurable (rem m j) := by
      unfold rem ratio ExcursionAnalyticB.P
      fun_prop
    have hBeta := ExcursionBetaIntegrable.integrable_halfline_beta
      (x := (m:ℝ)+1-k) (by linarith) (by linarith)
    apply (hBeta.const_mul (2*C)).mono' ((mR.mul (measurable_id.pow_const _)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    change ‖rem m j y * y^(-1-k)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg hy0.le _),
      ← mul_div_assoc,le_div_iff₀ (by positivity : 0<1+y)]
    rcases le_total y 1 with hy1 | hy1
    · calc
        _ ≤ (C*y^(m+1)*y^(-1-k)) * (1+y) := by
          gcongr
          exact hN y ⟨hy0.le,hy1⟩
        _ ≤ (C*y^(m+1)*y^(-1-k)) * 2 := by
          gcongr; linarith
        _ = _ := by
          rw [show (y:ℝ)^(m+1) = y^((m:ℝ)+1) by
            simpa only [Nat.cast_add,Nat.cast_one] using (Real.rpow_natCast y (m+1)).symm]
          rw [mul_assoc C, ← Real.rpow_add hy0,show (m:ℝ)+1 + (-1-k) = (m:ℝ)+1-k-1 by ring]
          ring
    · calc
        _ ≤ (C*y^m*y^(-1-k))*(1+y) := by
          gcongr
          exact hF y hy1
        _ ≤ (C*y^m*y^(-1-k))*(2*y) := by
          gcongr; linarith
        _ = _ := by
          rw [← Real.rpow_natCast]
          calc
            _ = (2*C)*(y^(m:ℝ)*y^(-1-k)*y^(1:ℝ)) := by rw [Real.rpow_one]; ring
            _ = _ := by rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]; congr 2; ring
  · rcases le_total y 1 with hy1 | hy1
    · apply (hN y ⟨hy,hy1⟩).trans
      apply mul_le_mul_of_nonneg_left _ hC
      rw [← Real.rpow_natCast, Nat.cast_add,Nat.cast_one]
      exact Real.rpow_le_rpow_of_exponent_ge' hy hy1 hk.le hhi.le
    · apply (hF y hy1).trans
      apply mul_le_mul_of_nonneg_left _ hC
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hy1 hlo.le

end ExcursionRatioRemainder
end
