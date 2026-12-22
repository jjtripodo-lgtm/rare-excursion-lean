module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace ExcursionWeightedTailTest

/-- Absolute integrability is required only after multiplying by the survival
function, not for the derivative over the whole half-line. -/
theorem weighted_layer_cake {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y)
    (g : ℝ → ℝ) (hg : Measurable g)
    (hi : Integrable (fun x => |g x| *(μ {ω | x < Y ω}).toReal)) :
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
      exact (integrable_const _).indicator (hs x)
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
  exact (integral_congr_ae (ae_of_all _ h₁)).trans
    ((integral_integral_swap (f := fun ω x => F (ω,x)) hF).trans
      (integral_congr_ae (ae_of_all _ h₂)))

theorem weighted_tail_limit {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : I → Ω → ℝ)
    (L : Filter I) [L.IsCountablyGenerated] (hY : ∀ᶠ i in L, Measurable (Y i))
    (s : I → ℝ) (g : I → ℝ → ℝ) (hg : ∀ᶠ i in L, Measurable (g i))
    (hi : ∀ᶠ i in L, Integrable (fun x => |g i x| *(μ {ω | x < Y i ω}).toReal))
    (G T B : ℝ → ℝ) (hB : Integrable B)
    (hd : ∀ᶠ i in L, ∀ᵐ x ∂volume,
      |g i x*(s i*(μ {ω | x < Y i ω}).toReal)| ≤ B x)
    (hLim : ∀ᵐ x ∂volume,
      Tendsto (fun i => g i x*(s i*(μ {ω | x < Y i ω}).toReal)) L (𝓝 (G x*T x))) :
    Tendsto (fun i => s i * ∫ ω, ∫ x in Iio (Y i ω), g i x ∂volume ∂μ) L
      (𝓝 (∫ x, G x*T x)) := by
  let P (i : I) (x : ℝ) := (μ {ω | x < Y i ω}).toReal
  have hP (i : I) (hm : Measurable (Y i)) : Measurable (P i) :=
    (measurable_measure_prodMk_left (ν := μ) (s := {p : ℝ × Ω | p.1 < Y i p.2})
      (measurableSet_lt measurable_fst (hm.comp measurable_snd))).ennreal_toReal
  have H : Tendsto (fun i => ∫ x, g i x*(s i*P i x)) L (𝓝 (∫ x, G x*T x)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · filter_upwards [hY,hg] with i hm hmg
      exact (hmg.mul (measurable_const.mul (hP i hm))).aestronglyMeasurable
    · simpa only [Real.norm_eq_abs] using hd
    · exact hB
    · exact hLim
  refine H.congr' ?_
  filter_upwards [hY,hg,hi] with i hm hmg hgi
  rw [weighted_layer_cake μ (Y i) hm (g i) hmg hgi, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp [P]; ring)

end ExcursionWeightedTailTest
