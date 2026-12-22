module

public import ExcursionResidualDerivative
public import ExcursionIndependentWordMoments

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace ExcursionResidualCritical
noncomputable section
open ExcursionUniformRemainder ExcursionPhysicalCorrector ExcursionTaylorBridge

theorem actual_R0_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) {κ : ℝ} (hna : (n:ℝ) < κ) (hnb : κ < (n:ℝ)+1)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ≥ 0, |R μ A n 0 y| ≤ C*y^κ := by
  obtain ⟨C₁,hC₁,hnear⟩ := actual_near_tail_bound μ A n hA hm
  obtain ⟨C₂,hC₂,hfar⟩ := actual_far_tail_bound μ A n hA hm
  have hk : 0 < κ := (Nat.cast_nonneg n).trans_lt hna
  let C := C₁+C₂*(2+(2:ℝ)^κ/κ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC₁' : C₁ ≤ C := le_add_of_nonneg_right (by positivity)
  have hC₂' : C₂*(2+(2:ℝ)^κ/κ) ≤ C := le_add_of_nonneg_left hC₁
  refine ⟨C,hC,fun y hy => ?_⟩
  by_cases h1 : 1 < y
  · have hpow : 1 ≤ y^κ := Real.one_le_rpow h1.le hk.le
    have hny : y^n ≤ y^κ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1.le hna.le
    have hlog : Real.log (1+y) ≤ ((2:ℝ)^κ/κ)*y^κ := by
      refine (Real.log_le_rpow_div (by linarith) hk).trans ?_
      refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith)
        (show 1+y ≤ 2*y by linarith) hk.le) hk.le).trans_eq ?_
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hy]; ring
    calc
      _ ≤ C₂*(1+y^n+Real.log (1+y)) := hfar.self_of_nhds y h1.le
      _ ≤ C₂*((2+(2:ℝ)^κ/κ)*y^κ) := by
        apply mul_le_mul_of_nonneg_left _ hC₂
        rw [add_mul,two_mul]
        linarith
      _ = (C₂*(2+(2:ℝ)^κ/κ))*y^κ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₂' (Real.rpow_nonneg hy _)
  · have hpow : y^(n+1) ≤ y^κ := by
      by_cases hz : y = 0
      · subst y
        simp [Real.zero_rpow hk.ne']
      rw [← Real.rpow_natCast,Nat.cast_succ]
      exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hy (Ne.symm hz)) (le_of_not_gt h1) hnb.le
    exact (hnear.self_of_nhds y ⟨hy,le_of_not_gt h1⟩).trans
      (mul_le_mul hC₁' hpow (pow_nonneg hy _) hC)

theorem measurable_R0 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ) :
    Measurable (R μ A n 0) := by
  rw [funext (original_rational_form μ A n hA 0)]
  apply Measurable.sub
  · apply Measurable.add (Real.measurable_log.comp (measurable_const.add measurable_id))
    refine Finset.measurable_sum (M := ℝ) (Finset.univ : Finset (Fin n)) (fun j _ => ?_)
    fun_prop
  · exact measurable_const

theorem mobius_R0_domination {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : Measure Ω) (A : Ω → ℝ) (ν : Measure Γ) (n : ℕ) {κ : ℝ}
    (hna : (n:ℝ) < κ) (hnb : κ < (n:ℝ)+1)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1)
    (Q S : Γ → ℝ) (mQ : Measurable Q) (mS : Measurable S)
    (hQ : ∀ᵐ x ∂ν, 0 ≤ Q x) (hS : ∀ᵐ x ∂ν, 0 ≤ S x)
    (hI : Integrable (fun x => (Q x)^κ) ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ≥ 0,
      Integrable (fun x => R μ A n 0 (Q x*y/(1+S x*y))) ν ∧
      (∀ᵐ x ∂ν, |R μ A n 0 (Q x*y/(1+S x*y))| ≤ (C*(Q x)^κ)*y^κ) := by
  obtain ⟨C,hC,hbound⟩ := actual_R0_bound μ A n hna hnb hA hm
  have hk : 0 < κ := (Nat.cast_nonneg n).trans_lt hna
  refine ⟨C,hC,fun y hy => ?_⟩
  have hD : ∀ᵐ x ∂ν, |R μ A n 0 (Q x*y/(1+S x*y))| ≤ (C*(Q x)^κ)*y^κ := by
    filter_upwards [hQ,hS] with x hqx hsx
    have hd : 1 ≤ 1+S x*y := le_add_of_nonneg_right (mul_nonneg hsx hy)
    have hd0 : 0 < 1+S x*y := zero_lt_one.trans_le hd
    have hn : 0 ≤ Q x*y/(1+S x*y) := div_nonneg (mul_nonneg hqx hy) hd0.le
    have hb : Q x*y/(1+S x*y) ≤ Q x*y :=
      div_le_self (mul_nonneg hqx hy) hd
    calc
      _ ≤ C*(Q x*y/(1+S x*y))^κ := hbound _ hn
      _ ≤ C*(Q x*y)^κ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn hb hk.le) hC
      _ = _ := by rw [Real.mul_rpow hqx hy,mul_assoc]
  refine ⟨((hI.const_mul C).mul_const (y^κ)).mono' ?_ ?_,hD⟩
  · exact ((measurable_R0 μ A n hA).comp ((mQ.mul measurable_const).div
      (measurable_const.add (mS.mul measurable_const)))).aestronglyMeasurable
  · simpa only [Real.norm_eq_abs] using hD

end
end ExcursionResidualCritical
