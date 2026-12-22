module

public import RareRawProductStrip
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

@[expose] public section

open MeasureTheory Set
open scoped MeasureTheory
namespace RareStripConditional
open RareHellingerProduct RareStripHellinger
noncomputable section

theorem sqrt_concave : ConcaveOn ℝ (Ici (0:ℝ)) Real.sqrt := by
  constructor
  · exact convex_Ici _
  intro x hx y hy a b ha hb hab
  change a*Real.sqrt x+b*Real.sqrt y ≤ Real.sqrt (a*x+b*y)
  have hnn := add_nonneg (mul_nonneg ha (Real.sqrt_nonneg x)) (mul_nonneg hb (Real.sqrt_nonneg y))
  have hnn' := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hsq : (a*Real.sqrt x+b*Real.sqrt y)^2 ≤ a*x+b*y := by
    have he : a*x+b*y-(a*Real.sqrt x+b*Real.sqrt y)^2 =
      a*b*(Real.sqrt x-Real.sqrt y)^2 := by
      calc
        _ = (a+b)*(a*Real.sqrt x^2+b*Real.sqrt y^2)-
            (a*Real.sqrt x+b*Real.sqrt y)^2 := by rw [hab,one_mul,Real.sq_sqrt hx,Real.sq_sqrt hy]
        _ = _ := by ring
    nlinarith only [he,mul_nonneg (mul_nonneg ha hb) (sq_nonneg (Real.sqrt x-Real.sqrt y))]
  have := Real.sq_sqrt hnn'
  nlinarith [Real.sqrt_nonneg (a*x+b*y)]

/-- Taking the actual conditional expectation of a density cannot increase
its squared Hellinger discrepancy from null. The clipping only chooses a
pointwise nonnegative representative of the a.e.-nonnegative conditional mean. -/
theorem cost_condExp_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (f : Ω → ℝ) (hf : Integrable f μ) (hf₀ : ∀ x, 0 ≤ f x) :
    (@cost Ω mΩ) μ (fun x => max 0 (μ[f|m] x)) (fun _ => 1) ≤ (@cost Ω mΩ) μ f (fun _ => 1) := by
  let g := fun x => max 0 (μ[f|m] x)
  have hgn (x) : 0 ≤ g x := le_max_left _ _
  have ha : g =ᵐ[μ] μ[f|m] := (condExp_nonneg (ae_of_all _ hf₀)).mono (fun x hx => max_eq_right hx)
  have hig : Integrable g μ := (integrable_condExp (f := f) (m := m)).congr ha.symm
  have eqInt : (∫ x, g x ∂μ) = ∫ x, f x ∂μ :=
    (integral_congr_ae ha).trans (integral_condExp hm)
  have hSi : Integrable (fun x => Real.sqrt (f x)) μ := by
    simpa [Real.sqrt_one] using @affinity_integrable Ω mΩ μ f (fun _ => 1) hf (integrable_const _) hf₀ (fun _ => zero_le_one)
  have hSgi : Integrable (fun x => Real.sqrt (g x)) μ := by
    simpa [Real.sqrt_one] using @affinity_integrable Ω mΩ μ g (fun _ => 1) hig (integrable_const _) hgn (fun _ => zero_le_one)
  have hJ := sqrt_concave.condExp_map_le hm (Real.continuous_sqrt.upperSemicontinuous.upperSemicontinuousOn _)
    (ae_of_all _ hf₀) isClosed_Ici hf hSi
  have hb : (∫ x, Real.sqrt (f x) ∂μ) ≤ ∫ x, Real.sqrt (g x) ∂μ := by
    rw [← integral_condExp (f := fun x => Real.sqrt (f x)) hm]
    apply integral_mono_ae integrable_condExp hSgi
    filter_upwards [hJ,ha] with x hx hxeq
    simpa only [Function.comp_def, hxeq] using hx
  have hcg := (@cost_affinity Ω mΩ μ g (fun _ => 1) hig (integrable_const _) hgn (fun _ => zero_le_one)).2
  have hcf := (@cost_affinity Ω mΩ μ f (fun _ => 1) hf (integrable_const _) hf₀ (fun _ => zero_le_one)).2
  change (@cost Ω mΩ) μ g (fun _ => 1) ≤ (@cost Ω mΩ) μ f (fun _ => 1)
  unfold affinity at hcg hcf
  simp only [Real.sqrt_one,mul_one,eqInt] at hcg hcf
  linarith

end
end RareStripConditional
