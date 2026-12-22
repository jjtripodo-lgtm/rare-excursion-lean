module

public import ExcursionResonanceActual
public import ExcursionAffineDistribution

@[expose] public section

open Filter Topology MeasureTheory
namespace ExcursionIntegerRoot
open ExcursionPerpetuityAtRoot ExcursionTaylorBridge

theorem actual_iid_resonance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n x, 0 ≤ A n x)
    (hi : ProbabilityTheory.iIndepFun A μ)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (n : ℕ) (hkI : Integrable (fun x => (A 0 x)^(n+1)) μ)
    (hroot : (∫ x, (A 0 x)^(n+1) ∂μ) = 1) :
    let X := fun x => perpetuity A x - 1
    let Delta := ∫ x, (1+X x)^(n+1)-(X x)^(n+1) ∂μ
    let R := centeredOrigResidual μ (A 0) n (analyticCandidate n (moments μ (A 0)) 0) 0
    Integrable (fun x => (1+X x)^(n+1)-(X x)^(n+1)) μ ∧ 1 ≤ Delta ∧
    R 0 = 0 ∧ (∀ i : Fin n, iteratedDeriv (i.val+1) R 0 = 0) ∧
    jet R (n+1) = (-1:ℝ)^n * (Delta/(n+1:ℕ)) ∧ jet R (n+1) ≠ 0 := by
  let X := fun x => perpetuity A x - 1
  have hK : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hRI : Integrable (fun x => (A 0 x)^((n+1:ℕ):ℝ)) μ := by
    simpa only [Real.rpow_natCast] using hkI
  have hR : (∫ x, (A 0 x)^((n+1:ℕ):ℝ) ∂μ) = 1 := by
    simpa only [Real.rpow_natCast] using hroot
  have hs (j : ℕ) (hj0 : 0 < j) (hj : j < n+1) :
      Integrable (fun x => (X x)^j) μ ∧
      (∫ x, (X x)^j ∂μ) = (∫ x, (A 0 x)^j ∂μ) * (∫ x, (perpetuity A x)^j ∂μ) := by
    simpa only [Real.rpow_natCast] using
      ExcursionAffine.stationary_lower_moment A hA hn hi hd hnot
        (p := (j:ℝ)) (by exact_mod_cast hj0) (by exact_mod_cast hj) hRI hR
  have hX (j : ℕ) (hj : j < n+1) : Integrable (fun x => (X x)^j) μ := by
    by_cases hj0 : j = 0
    · simp [hj0]
    · exact (hs j (Nat.pos_of_ne_zero hj0) hj).1
  have hAI (j : Fin n) : Integrable (fun x => (A 0 x)^(j.val+1)) μ := by
    have hlt : j.val+1 < n+1 := Nat.succ_lt_succ j.isLt
    exact (by
      simpa only [Real.rpow_natCast] using
        (ExcursionStrictMoment.subroot (A 0) (hA 0) (hn 0) hnot
          (p := ((j.val+1:ℕ):ℝ)) (by positivity) (by exact_mod_cast hlt) hRI hR).1)
  have hm (j : Fin n) : moments μ (A 0) j.val ≠ 1 := by
    have hlt : j.val+1 < n+1 := Nat.succ_lt_succ j.isLt
    apply ne_of_lt
    simpa only [moments, Real.rpow_natCast] using
      (ExcursionStrictMoment.subroot (A 0) (hA 0) (hn 0) hnot
        (p := ((j.val+1:ℕ):ℝ)) (by positivity) (by exact_mod_cast hlt) hRI hR).2
  have hM (j : Fin n) : (∫ x, X x^(j.val+1) ∂μ) =
      moments μ (A 0) j.val * (∫ x, (1+X x)^(j.val+1) ∂μ) := by
    simpa only [moments, X, show ∀ x : ℝ, 1+(x-1)=x by intro x; ring] using
      (hs (j.val+1) (by omega) (by omega)).2
  have hinc := ExcursionBinomialCorrector.measure_increment μ X (n+1) hX
  have hnon : ∀ᵐ x ∂μ, 0 ≤ X x := by
    filter_upwards [ExcursionAffine.ae_affine_identity A hA hn hi hd hnot hK hRI hR] with x hx
    change 0 ≤ perpetuity A x - 1
    rw [hx, add_sub_cancel_left]
    exact mul_nonneg (hn 0 x) (tsum_nonneg (fun _ => Finset.prod_nonneg (fun j _ => hn (j+1) x)))
  have hlow := (local_original_law_cancellation μ (A 0) n hAI hm).self_of_nhds
  rw [neg_zero] at hlow
  exact ⟨hinc.1, resonance_increment_ge_one μ X n hX hnon, hlow.1, hlow.2,
    actualResidual_resonance μ (A 0) μ X n hAI hX hm hM,
    resonance_jet_ne_zero μ (A 0) μ X n hAI hX hm hM hnon⟩

end ExcursionIntegerRoot
