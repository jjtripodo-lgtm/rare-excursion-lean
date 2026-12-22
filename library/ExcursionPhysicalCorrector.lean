module

public import ExcursionTaylorJet
public import ExcursionStrictMoment

@[expose] public section

open MeasureTheory Filter Topology
namespace ExcursionPhysicalCorrector
open ExcursionTaylorBridge

noncomputable def H {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (t y : ℝ) : ℝ :=
  -corrector n (analyticCandidate n (moments μ A) (-t)) (-y)

noncomputable def B {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (t : ℝ) : ℝ := ∫ ω, H μ A n t (A ω*t) ∂μ

noncomputable def R {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (t y : ℝ) : ℝ :=
  Real.log (1+y) + (∫ ω, H μ A n t (A ω * ((t+y)/(1+y))) ∂μ)
  - H μ A n t y - B μ A n t

theorem centered {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (t : ℝ) : R μ A n t 0 = 0 := by
  simp [R, B, H, corrector, pow_succ]

/-- Literal local cancellation for the original observable, including the
constant term and with no critical-order moment invoked. -/
theorem physical_cancellation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) :
    ∀ᶠ t : ℝ in 𝓝 0, R μ A n t 0 = 0 ∧
      ∀ i : Fin n, iteratedDeriv (i.val+1) (R μ A n t) 0 = 0 := by
  have htend : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  filter_upwards [htend.eventually (local_actual_law_cancellation μ A n hA hm)] with t ht
  refine ⟨centered μ A n t, ?_⟩
  intro i
  let L := lawResidual μ A n (analyticCandidate n (moments μ A) (-t)) (-t)
  have he : R μ A n t = fun y => (-B μ A n t) + -(L (-y)) := by
    funext y
    have ha (ω : Ω) : -(A ω * ((t+y)/(1+y))) = A ω * ((-t + -y)/(1 - -y)) := by
      rw [← neg_add, sub_neg_eq_add, neg_div, mul_neg]
    unfold R H L lawResidual
    simp only [ha, sub_neg_eq_add, integral_neg]
    ring
  rw [he, iteratedDeriv_const_add (Nat.succ_pos _) _, iteratedDeriv_fun_neg, iteratedDeriv_comp_neg]
  simp only [neg_zero]
  have hh : iteratedDeriv (i.val+1) L 0 = 0 := ht i
  simp [hh]

end ExcursionPhysicalCorrector

namespace ExcursionPhysicalCorrector
open ExcursionTaylorBridge

/-- Instantiation of the centered physical corrector under the paper's
moment-root condition; no independent moment or nonunit premise is needed. -/
theorem physical_cancellation_at_root {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Ω → ℝ) (n : ℕ) {k : ℝ} (hnk : (n : ℝ) < k)
    (hA : Measurable A) (hAn : ∀ x, 0 ≤ A x) (hnot : ¬ (A =ᵐ[μ] fun _ => (1 : ℝ)))
    (hki : Integrable (fun ω => A ω ^ k) μ) (hroot : (∫ ω, A ω ^ k ∂μ) = 1) :
    ∀ᶠ t : ℝ in 𝓝 0, R μ A n t 0 = 0 ∧
      ∀ i : Fin n, iteratedDeriv (i.val+1) (R μ A n t) 0 = 0 := by
  have hs (j : Fin n) :
      Integrable (fun ω => (A ω)^(j.val+1)) μ ∧ moments μ A j.val < 1 := by
    have hi : (↑(j.val+1) : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have hp : 0 < (↑(j.val+1) : ℝ) := by positivity
    simpa only [Real.rpow_natCast, moments] using
      ExcursionStrictMoment.subroot A hA hAn hnot hp (hi.trans_lt hnk) hki hroot
  exact physical_cancellation μ A n (fun j => (hs j).1) (fun i => (hs i).2.ne)

end ExcursionPhysicalCorrector
