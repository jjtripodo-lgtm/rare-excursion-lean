module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace ExcursionSignedProfile

/-- Absolute integrability is required only after multiplying by the survival
function, not for the derivative over the whole half-line. -/
theorem weighted_layer_cake {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (Y : Ω → ℝ) (hY : Measurable Y)
    (g : ℝ → ℝ) (hg : Measurable g)
    (hfin : ∀ x, g x ≠ 0 → μ {ω | x < Y ω} ≠ ⊤)
    (hi : Integrable (fun x => |g x| *(μ {ω | x < Y ω}).toReal)) :
    Integrable (fun ω => ∫ x in Iio (Y ω), g x ∂volume) μ ∧
    (∫ ω, ∫ x in Iio (Y ω), g x ∂volume ∂μ) =
      ∫ x, g x*(μ {ω | x < Y ω}).toReal := by
  let E : Set (Ω × ℝ) := {p | p.2 < Y p.1}
  have hE : MeasurableSet E := measurableSet_lt measurable_snd (hY.comp measurable_fst)
  let F : Ω × ℝ → ℝ := E.indicator (fun p => g p.2)
  have hs (x : ℝ) : MeasurableSet {ω | x < Y ω} := measurableSet_lt measurable_const hY
  have hnorm (x : ℝ) (ω : Ω) :
      ‖F (ω,x)‖ = ({ω | x < Y ω} : Set Ω).indicator (fun _ => |g x|) ω := by
    by_cases h : x < Y ω <;> simp [F,E,h,Real.norm_eq_abs]
  have hF : Integrable F (μ.prod volume) := by
    refine (integrable_prod_iff' ((hg.comp measurable_snd).indicator hE).aestronglyMeasurable).2 ⟨?_,?_⟩
    · apply ae_of_all
      intro x
      change Integrable (({ω | x < Y ω} : Set Ω).indicator (fun _ => g x)) μ
      by_cases hz : g x = 0
      · simp [hz]
      · exact (integrable_indicator_iff (hs x)).2 (integrableOn_const (hfin x hz))
    · refine hi.congr (ae_of_all _ fun x => ?_)
      change |g x| * (μ {ω | x < Y ω}).toReal = ∫ ω, ‖F (ω, x)‖ ∂μ
      simp_rw [hnorm x, integral_indicator (hs x), setIntegral_const, smul_eq_mul]
      exact mul_comm _ _
  have h₁ (ω : Ω) : (∫ x in Iio (Y ω), g x ∂volume) = ∫ x, F (ω,x) := by
    rw [← integral_indicator measurableSet_Iio]
    rfl
  have h₂ (x : ℝ) : (∫ ω, F (ω,x) ∂μ) = g x * (μ {ω | x < Y ω}).toReal := by
    change (∫ ω, ({ω | x < Y ω} : Set Ω).indicator (fun _ => g x) ω ∂μ) = _
    rw [integral_indicator (hs x), setIntegral_const, smul_eq_mul, mul_comm]
    rfl
  refine ⟨hF.integral_prod_left.congr (ae_of_all _ fun x => (h₁ x).symm), ?_⟩
  exact (integral_congr_ae (ae_of_all _ h₁)).trans
    ((integral_integral_swap (f := fun ω x => F (ω,x)) hF).trans
      (integral_congr_ae (ae_of_all _ h₂)))

end ExcursionSignedProfile
