module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import RareLeCamQuantization

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
namespace RareLeCamQuantization

/-- A mean-one nonnegative likelihood loses at most twice its clipping deficit
in the tail above twice the clipping threshold. -/
theorem mean_one_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (hf : Integrable f μ) (hmf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hmean : ∫ x, f x ∂μ = 1)
    {M : ℝ} (hM : 0 ≤ M) (hT : MeasurableSet {x | 2*M < f x}) :
    (∫ x in {x | 2*M < f x}, f x ∂μ) ≤
      2*(1 - ∫ x, min (f x) M ∂μ) := by
  let S := {x | 2*M < f x}
  have hclip : Integrable (fun x => min (f x) M) μ :=
    hf.mono' ((hmf.min measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hn x) hM)]
        exact min_le_left _ _)
  change (∫ x in S, f x ∂μ) ≤ _
  rw [← integral_indicator hT, ← hmean, ← integral_sub hf hclip, ← integral_const_mul]
  apply integral_mono (hf.indicator hT) ((hf.sub hclip).const_mul 2)
  intro x
  change S.indicator f x ≤ 2*(f x-min (f x) M)
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    change 2*M < f x at hx
    rw [min_eq_right (by linarith)]
    linarith
  · rw [Set.indicator_of_notMem hx]
    linarith [min_le_left (f x) M]

/-- If the clipping expectations converge, eventual uniform integrability
follows without separately assuming any upper moment. Ω may vary with n. -/
theorem eventual_tail_of_clipping {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (f : ∀ n, Ω n → ℝ)
    (hf : ∀ n, Integrable (f n) (μ n))
    (hn : ∀ n x, 0 ≤ f n x) (hm : ∀ n, (∫ x, f n x ∂(μ n)) = 1)
    (hMeas : ∀ n, Measurable (f n)) (C : ℝ → ℝ)
    (hclip : ∀ M ≥ 0, Tendsto (fun n => ∫ x, min (f n x) M ∂(μ n)) atTop (𝓝 (C M)))
    (hC : Tendsto C atTop (𝓝 1)) :
    ∀ ε > 0, ∀ᶠ M : ℝ in atTop, ∀ᶠ n in atTop,
      (∫ x in {x | 2*M < f n x}, f n x ∂(μ n)) < ε := by
  intro ε hε
  have hh : ∀ᶠ M in atTop, 1-ε/4 < C M :=
    (tendsto_order.1 hC).1 _ (by linarith)
  have hv : ∀ᶠ M : ℝ in atTop, 0 ≤ M := eventually_ge_atTop _
  filter_upwards [hh, hv] with M hM₁ hM₀
  have H : ∀ᶠ n in atTop, 1-ε/2 <
      (∫ x, min (f n x) M ∂(μ n)) :=
    (tendsto_order.1 (hclip M hM₀)).1 _ (by linarith)
  filter_upwards [H] with n h
  refine (mean_one_tail_bound (μ n) (f n) (hf n) (hMeas n) (hn n) (hm n) hM₀
    (measurableSet_lt measurable_const (hMeas n))).trans_lt ?_
  linarith

/-- The limit experiment's clipping means converge to its actual mean. -/
theorem clip_mean_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hmeas : Measurable f) (hf : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) :
    Tendsto (fun M : ℝ => ∫ x, min (f x) M ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence f
  · exact Filter.Eventually.of_forall fun _ => (hmeas.min measurable_const).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hn x) hM)]
      exact min_le_left _ _
  · exact hf
  · refine ae_of_all _ fun x => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (f x)] with M hM
    exact (min_eq_left hM).symm

/-- The bounded continuous test characterization of weak scalar likelihood
convergence, together with mean one, implies eventual UI. -/
theorem eventual_tail_of_weak_tests {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : ∀ n, Measure (Ω n)) (f : ∀ n, Ω n → ℝ)
    (μ₀ : Measure Ω₀) (f₀ : Ω₀ → ℝ)
    (hMeas : ∀ n, Measurable (f n)) (hMeas₀ : Measurable f₀)
    (hf : ∀ n, Integrable (f n) (μ n)) (hf₀ : Integrable f₀ μ₀)
    (hn : ∀ n x, 0 ≤ f n x) (hn₀ : ∀ x, 0 ≤ f₀ x)
    (hm : ∀ n, (∫ x, f n x ∂(μ n)) = 1) (hm₀ : (∫ x, f₀ x ∂μ₀) = 1)
    (hweak : ∀ g : ℝ → ℝ, Continuous g → (∃ B : ℝ, ∀ x, |g x| ≤ B) →
      Tendsto (fun n => ∫ x, g (f n x) ∂(μ n)) atTop (𝓝 (∫ x, g (f₀ x) ∂μ₀))) :
    ∀ ε > 0, ∀ᶠ M : ℝ in atTop, ∀ᶠ n in atTop,
      (∫ x in {x | 2*M < f n x}, f n x ∂(μ n)) < ε := by
  let C := fun M : ℝ => ∫ x, min (f₀ x) M ∂μ₀
  have hC : Tendsto C atTop (𝓝 1) := by
    rw [← hm₀]
    exact clip_mean_tendsto μ₀ f₀ hMeas₀ hf₀ hn₀
  refine eventual_tail_of_clipping μ f hf hn hm hMeas C (fun M hM => ?_) hC
  let g : ℝ → ℝ := fun x => max 0 (min x M)
  have hg : Continuous g := continuous_const.max (continuous_id.min continuous_const)
  have hgb : ∀ x, |g x| ≤ M := by
    intro x
    dsimp [g]
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le hM (min_le_right _ _)
  have h := hweak g hg ⟨M,hgb⟩
  simpa [g, C, max_eq_right (le_min (hn _ _) hM), max_eq_right (le_min (hn₀ _) hM)] using h

/-- Eventual joint overflow UI for every fixed finite parameter grid. -/
theorem eventual_joint_tail_of_weak_tests {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω₀ ι : Type*} [MeasurableSpace Ω₀] [Fintype ι]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (L : ∀ n, ι → Ω n → ℝ) (μ₀ : Measure Ω₀) (L₀ : ι → Ω₀ → ℝ)
    (hMeas : ∀ n i, Measurable (L n i)) (hMeas₀ : ∀ i, Measurable (L₀ i))
    (hf : ∀ n i, Integrable (L n i) (μ n)) (hf₀ : ∀ i, Integrable (L₀ i) μ₀)
    (hn : ∀ n i x, 0 ≤ L n i x) (hn₀ : ∀ i x, 0 ≤ L₀ i x)
    (hm : ∀ n i, (∫ x, L n i x ∂(μ n)) = 1)
    (hm₀ : ∀ i, (∫ x, L₀ i x ∂μ₀) = 1)
    (hweak : ∀ i (g : ℝ → ℝ), Continuous g → (∃ B : ℝ, ∀ x, |g x| ≤ B) →
      Tendsto (fun n => ∫ x, g (L n i x) ∂(μ n)) atTop (𝓝 (∫ x, g (L₀ i x) ∂μ₀))) :
    ∀ ε > 0, ∀ᶠ M : ℝ in atTop, ∀ᶠ n in atTop, ∀ i,
      (∫ x in {x | ∃ j, M < L n j x}, L n i x ∂(μ n)) < ε := by
  intro ε hε
  have hh : ∀ᶠ K : ℝ in atTop, ∀ i, ∀ᶠ n in atTop,
      (∫ x in {x | 2*K < L n i x}, L n i x ∂(μ n)) < ε/2 := by
    rw [Filter.eventually_all]
    intro i
    exact eventual_tail_of_weak_tests μ (fun n => L n i) μ₀ (L₀ i)
      (fun n => hMeas n i) (hMeas₀ i) (fun n => hf n i) (hf₀ i)
      (fun n => hn n i) (hn₀ i) (fun n => hm n i) (hm₀ i) (hweak i)
      (ε/2) (by linarith)
  obtain ⟨K,hK,hKi⟩ := ((eventually_ge_atTop (0 : ℝ)).and hh).exists
  have hN : ∀ᶠ n in atTop, ∀ i,
      (∫ x in {x | 2*K < L n i x}, L n i x ∂(μ n)) < ε/2 :=
    Filter.eventually_all.2 hKi
  filter_upwards [eventually_ge_atTop (1 + (2*K*(Fintype.card ι : ℝ))/(ε/2))] with M hM
  have hKn : 0 ≤ 2*K*(Fintype.card ι : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hK) (Nat.cast_nonneg _)
  have hpos : 0 < M := by
    have := div_nonneg hKn (by linarith : 0 ≤ ε/2)
    linarith
  have hdiv : 2*K*(Fintype.card ι : ℝ) / M < ε/2 := by
    apply (div_lt_iff₀ hpos).2
    have hs : (2*K*(Fintype.card ι : ℝ)) / (ε/2) < M := by linarith
    have hs' := (div_lt_iff₀ (by linarith : 0 < ε/2)).1 hs
    nlinarith
  filter_upwards [hN] with n hn'
  intro i
  have hb := joint_overflow_mass_le (μ n) (L n) (hMeas n) (hf n) (hn n) (hm n)
    i (by linarith : 0 ≤ 2*K) hpos
  linarith [hn' i]
end RareLeCamQuantization
