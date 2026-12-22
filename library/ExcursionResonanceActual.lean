module

public import ExcursionTaylorJet
public import ExcursionBinomialCorrector

@[expose] public section

open Filter Topology MeasureTheory
open scoped BigOperators Matrix
namespace ExcursionTaylorBridge
open Polynomial

theorem signedResidual_first (n : ℕ) (m : ℕ → ℝ) (d : Fin n → ℝ) :
    iteratedDeriv (n+1) (signedResidual n m d 0) 0 =
      (n.factorial : ℝ) + (n+1).factorial *
        ∑ j : Fin n, d j * (m j.val * (n.choose j.val : ℝ)) := by
  let r := n+1
  have hi : ContDiff ℝ r (fun u : ℝ => u) := contDiff_id
  have hlog : ContDiffAt ℝ r (fun u : ℝ => -Real.log (1-u)) 0 :=
    ((contDiff_const.sub hi).contDiffAt.log (by simp)).neg
  have hterm (j : Fin n) : ContDiffAt ℝ r (fun u : ℝ =>
      d j * (m j.val * ((0+u)/(1-u))^(j.val+1) - u^(j.val+1))) 0 :=
    contDiffAt_const.mul ((contDiffAt_const.mul (frac_smooth j.val r 0)).sub
      (hi.pow _).contDiffAt)
  unfold signedResidual
  rw [iteratedDeriv_fun_add hlog (ContDiffAt.sum fun j _ => hterm j),
      iteratedDeriv_fun_sum (fun j _ => hterm j), log_kernel_actual]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub
      (contDiffAt_const.mul (frac_smooth j.val r 0)) (hi.pow _).contDiffAt,
      iteratedDeriv_const_mul_field, fractional_kernel_actual j.val (n+1) n le_rfl]
  have hz : iteratedDeriv (n+1) (fun u : ℝ => u^(j.val+1)) 0 = 0 := by
    have h := jet_power (j.val+1) (n+1)
    have he : n+1 ≠ j.val+1 := by omega
    simp only [he, ↓reduceIte] at h
    unfold jet at h
    exact (div_eq_zero_iff.mp h).resolve_right (by positivity)
  rw [hz, sub_zero]
  change d j * (m j.val * ((n+1).factorial * matrixKernel j.val n 0)) =
    (n+1).factorial * (d j * (m j.val * (n.choose j.val : ℝ)))
  rw [matrixKernel_zero]
  ring

theorem actualResidual_first {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) (n : ℕ) (d : Fin n → ℝ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ) :
    iteratedDeriv (n+1) (centeredOrigResidual μ A n d 0) 0 =
      -((-1 : ℝ)^(n+1) *
       ((n.factorial : ℝ) + (n+1).factorial *
        ∑ j : Fin n, d j * (moments μ A j.val * (n.choose j.val : ℝ)))) := by
  have he : centeredOrigResidual μ A n d 0 =
      (fun y => -rawOrigResidual μ A n d 0 0 -
         signedResidual n (moments μ A) d 0 (-y)) := by
    funext y
    unfold centeredOrigResidual
    rw [orig_eq_neg, lawResidual_eq _ _ _ _ _ _ hA, neg_zero]
    ring
  rw [he, iteratedDeriv_const_sub (Nat.succ_pos _), iteratedDeriv_neg,
    iteratedDeriv_comp_neg, neg_zero, signedResidual_first]
  rfl

theorem candidate_at_zero_stationary (n : ℕ) (m M S : ℕ → ℝ)
    (h0 : M 0 = 1) (hm : ∀ i : Fin n, m i.val ≠ 1)
    (hM : ∀ j : Fin n, M (j.val+1) = m j.val * S (j.val+1))
    (hS : ∀ i : Fin n, S (i.val+1) = M (i.val+1) +
      ExcursionBinomialCorrector.increment M (i.val+1)) :
    ∀ j : Fin n, analyticCandidate n m 0 j = S (j.val+1)/(j.val+1:ℕ) := by
  let w : Fin n → ℝ := fun j => S (j.val+1)/(j.val+1:ℕ)
  have hsum (i : Fin n) :
      (∑ j : Fin n, m j.val * (i.val.choose j.val : ℝ) * w j) =
        ∑ j ∈ Finset.range (i.val+1), (i.val.choose j : ℝ) * M (j+1)/(j+1:ℕ) := by
    calc
      _ = ∑ j : Fin n, (i.val.choose j.val : ℝ) * M (j.val+1)/(j.val+1:ℕ) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hM j]
        simp only [w]
        ring
      _ = ∑ j ∈ Finset.range n, (i.val.choose j : ℝ) * M (j+1)/(j+1:ℕ) :=
        Fin.sum_univ_eq_sum_range (fun j : ℕ =>
          (i.val.choose j : ℝ) * M (j+1)/(j+1:ℕ)) n
      _ = _ := by
        symm
        apply Finset.sum_subset (show Finset.range (i.val+1) ⊆ Finset.range n from
          fun j hj => Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (Nat.succ_le_of_lt i.isLt)))
        intro j hj hji
        have hj' : i.val < j := by simp only [Finset.mem_range] at hji; omega
        simp [Nat.choose_eq_zero_of_lt hj']
  have hw : correctorMatrix n m 0 *ᵥ w = force n := by
    funext i
    unfold Matrix.mulVec dotProduct correctorMatrix force
    simp only [matrixKernel_zero, sub_mul, Finset.sum_sub_distrib]
    rw [show (∑ j : Fin n, (if i = j then (1:ℝ) else 0) * w j) = w i by
      simp [ite_mul], hsum, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, one_mul]
    have hrow := ExcursionBinomialCorrector.row_eq_increment M h0 i.val
    unfold ExcursionBinomialCorrector.normalizedRow at hrow
    have hrow' := congrArg (fun x : ℝ => x * (i.val+1:ℕ)) hrow
    have hi : ((i.val+1:ℕ):ℝ) ≠ 0 := by positivity
    have hs := congrArg (fun x : ℝ => x / (i.val+1:ℕ)) (hS i)
    rw [add_div] at hs
    dsimp [w]
    linarith
  intro j
  have hnz : IsUnit (correctorMatrix n m 0).det :=
    (correctorMatrix_locally_nonsingular n m hm).self_of_nhds
  change ((correctorMatrix n m 0)⁻¹ *ᵥ force n) j = w j
  rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hnz, Matrix.one_mulVec]

theorem actualResidual_resonance {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (A : Ω → ℝ) (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (X : Ξ → ℝ) (n : ℕ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hX : ∀ j < n+1, Integrable (fun ω => X ω ^ j) ν)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1)
    (hM : ∀ j : Fin n, (∫ ω, X ω ^ (j.val+1) ∂ν) =
      moments μ A j.val * (∫ ω, (1+X ω)^(j.val+1) ∂ν)) :
    jet (centeredOrigResidual μ A n (analyticCandidate n (moments μ A) 0) 0) (n+1) =
      (-1:ℝ)^n * ((∫ ω, ((1+X ω)^(n+1)-(X ω)^(n+1)) ∂ν)/(n+1:ℕ)) := by
  let M : ℕ → ℝ := fun k => ∫ ω, X ω ^ k ∂ν
  let S : ℕ → ℝ := fun k => ∫ ω, (1+X ω) ^ k ∂ν
  have h0 : M 0 = 1 := by simp [M]
  have hS (j : Fin n) :
      S (j.val+1) = M (j.val+1) + ExcursionBinomialCorrector.increment M (j.val+1) := by
    have hj : j.val+1 < n+1 := Nat.succ_lt_succ j.isLt
    have hp := ExcursionBinomialCorrector.measure_increment ν X (j.val+1)
      (fun k hk => hX k (Nat.lt_trans hk hj))
    have he : (fun ω => (1+X ω)^(j.val+1)) =
        (fun ω => (1+X ω)^(j.val+1)-X ω^(j.val+1)+X ω^(j.val+1)) := by
      funext ω
      ring
    unfold S
    rw [he, integral_add hp.1 (hX _ hj), hp.2]
    exact add_comm _ _
  have hD := candidate_at_zero_stationary n (moments μ A) M S h0 hm hM hS
  unfold jet
  rw [actualResidual_first _ _ _ _ hA]
  have hsum :
      (∑ j : Fin n, analyticCandidate n (moments μ A) 0 j *
        (moments μ A j.val * (n.choose j.val : ℝ))) =
        ∑ j ∈ Finset.range n, (n.choose j : ℝ) * M (j+1)/(j+1:ℕ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hD j]
    have hMj : M (j.val+1) = moments μ A j.val * S (j.val+1) := hM j
    rw [hMj]
    ring
  rw [hsum, ← ExcursionBinomialCorrector.resonance_measure ν X n hX]
  unfold ExcursionBinomialCorrector.normalizedRow
  change -((-1:ℝ)^(n+1) * ((n.factorial : ℝ) +
    (n+1).factorial * _)) / ((n+1).factorial : ℝ) = _
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have ha : (n.factorial : ℝ) ≠ 0 := by positivity
  have hb : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem resonance_increment_ge_one {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (X : Ξ → ℝ) (n : ℕ)
    (hX : ∀ j < n+1, Integrable (fun ω => X ω ^ j) ν)
    (hpos : ∀ᵐ ω ∂ν, 0 ≤ X ω) :
    1 ≤ ∫ ω, ((1+X ω)^(n+1)-(X ω)^(n+1)) ∂ν := by
  have hI := ExcursionBinomialCorrector.measure_increment ν X (n+1) hX
  have hM : ∀ j ∈ Finset.range (n+1), 0 ≤ (∫ ω, X ω ^ j ∂ν) := by
    intro j hj
    exact integral_nonneg_of_ae (hpos.mono (fun ω hω => pow_nonneg hω j))
  rw [hI.2]
  unfold ExcursionBinomialCorrector.increment
  have h := Finset.single_le_sum
    (f := fun j : ℕ => ((n+1).choose j : ℝ) * ∫ ω, X ω ^ j ∂ν)
    (fun j hj => mul_nonneg (by positivity) (hM j hj))
    (show 0 ∈ Finset.range (n+1) by simp)
  simpa using h

theorem resonance_jet_ne_zero {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (A : Ω → ℝ) (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (X : Ξ → ℝ) (n : ℕ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hX : ∀ j < n+1, Integrable (fun ω => X ω ^ j) ν)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1)
    (hM : ∀ j : Fin n, (∫ ω, X ω ^ (j.val+1) ∂ν) =
      moments μ A j.val * (∫ ω, (1+X ω)^(j.val+1) ∂ν))
    (hpos : ∀ᵐ ω ∂ν, 0 ≤ X ω) :
    jet (centeredOrigResidual μ A n (analyticCandidate n (moments μ A) 0) 0) (n+1) ≠ 0 := by
  rw [actualResidual_resonance μ A ν X n hA hX hm hM]
  apply mul_ne_zero (pow_ne_zero _ (by norm_num))
  exact div_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one
    (resonance_increment_ge_one ν X n hX hpos))) (by positivity)

end ExcursionTaylorBridge
