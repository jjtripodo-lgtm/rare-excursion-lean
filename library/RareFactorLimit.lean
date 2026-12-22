module

public import RareExponentialLimit

@[expose] public section

open MeasureTheory Filter
open scoped Topology
namespace RareFactorLimit

/-- The likelihood of the limiting experiment has a measurable version on
the observations alone if each finite cutoff likelihood does. -/
theorem nonnegative_factor_of_convergence_in_measure {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (F : X → Y) (f : ℕ → X → ℝ) (L : X → ℝ) (g : ℕ → Y → ℝ)
    (mg : ∀ n, Measurable (g n)) (hn : ∀ᵐ x ∂μ, 0 ≤ L x)
    (e : ∀ n, f n =ᵐ[μ] (g n ∘ F))
    (h : TendstoInMeasure μ f atTop L) :
    ∃ G : Y → ℝ, Measurable G ∧ (∀ y, 0≤G y) ∧ L =ᵐ[μ] (G ∘ F) := by
  obtain ⟨ns,_,hns⟩ := h.exists_seq_tendsto_ae
  let G (y : Y) := (liminf (fun n => ENNReal.ofReal (g (ns n) y)) atTop).toReal
  have hg : Measurable G := (Measurable.liminf (fun n => (mg (ns n)).ennreal_ofReal)).ennreal_toReal
  refine ⟨G,hg,fun _ => ENNReal.toReal_nonneg,?_⟩
  have eh : ∀ᵐ x ∂μ, ∀ n, f n x = g n (F x) := ae_all_iff.2 e
  filter_upwards [hn,eh,hns] with x hx he ht
  change L x = G (F x)
  have hE := (ENNReal.continuous_ofReal.tendsto _).comp ht
  have hh : Tendsto (fun n => ENNReal.ofReal (g (ns n) (F x))) atTop
      (𝓝 (ENNReal.ofReal (L x))) := by
    refine hE.congr (fun n => ?_)
    exact congrArg ENNReal.ofReal (he (ns n))
  unfold G
  rw [hh.liminf_eq,ENNReal.toReal_ofReal hx]

theorem nonnegative_factor_of_L1 {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (F : X → Y) (f : ℕ → X → ℝ) (L : X → ℝ) (g : ℕ → Y → ℝ)
    (mg : ∀ n, Measurable (g n)) (hn : ∀ᵐ x ∂μ, 0 ≤ L x)
    (hf : ∀ n, Integrable (f n) μ) (hL : Integrable L μ)
    (e : ∀ n, f n =ᵐ[μ] (g n ∘ F))
    (h : Tendsto (fun n => ∫ x, |f n x - L x| ∂μ) atTop (𝓝 0)) :
    ∃ G : Y → ℝ, Measurable G ∧ (∀ y, 0≤G y) ∧ L =ᵐ[μ] (G ∘ F) := by
  apply nonnegative_factor_of_convergence_in_measure μ F f L g mg hn e
  apply tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 1) (by simp) (by simp)
  have s := (ENNReal.continuous_ofReal.tendsto 0).comp h
  rw [ENNReal.ofReal_zero] at s
  refine s.congr ?_
  intro n
  have hfn := (hf n).sub hL
  rw [eLpNorm_one_eq_lintegral_eNorm hfn.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hfn]
  simp only [Function.comp_apply,Pi.sub_apply,Real.norm_eq_abs]

end RareFactorLimit
