module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace RareVectorTailTest

/-- Absolute integrability is required only after multiplying by the survival
function, not for the derivative over the whole half-line. -/
theorem weighted_layer_cake {Ω : Type*} [MeasurableSpace Ω]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [SFinite μ] (Y : Ω → ℝ) (hY : Measurable Y)
    (g : ℝ → E) (hg : Measurable g)
    (hfin : ∀ x, g x ≠ 0 → μ {ω | x < Y ω} ≠ ⊤)
    (hi : Integrable (fun x => ‖g x‖ *(μ {ω | x < Y ω}).toReal)) :
    Integrable (fun ω => ∫ x in Iio (Y ω), g x ∂volume) μ ∧
    (∫ ω, ∫ x in Iio (Y ω), g x ∂volume ∂μ) =
      ∫ x, (μ {ω | x < Y ω}).toReal • g x := by
  let cut : Set (Ω × ℝ) := {p | p.2 < Y p.1}
  have hE : MeasurableSet cut := measurableSet_lt measurable_snd (hY.comp measurable_fst)
  let F : Ω × ℝ → E := cut.indicator (fun p => g p.2)
  have hs (x : ℝ) : MeasurableSet {ω | x < Y ω} := measurableSet_lt measurable_const hY
  have hnorm (x : ℝ) (ω : Ω) :
      ‖F (ω,x)‖ = ({ω | x < Y ω} : Set Ω).indicator (fun _ => ‖g x‖) ω := by
    by_cases h : x < Y ω <;> simp [F,cut,h]
  have hF : Integrable F (μ.prod volume) := by
    refine (integrable_prod_iff' ((hg.comp measurable_snd).indicator hE).aestronglyMeasurable).2 ⟨?_,?_⟩
    · apply ae_of_all
      intro x
      change Integrable (({ω | x < Y ω} : Set Ω).indicator (fun _ => g x)) μ
      by_cases hz : g x = 0
      · simp [hz]
      · exact (integrable_indicator_iff (hs x)).2 (integrableOn_const (hfin x hz))
    · refine hi.congr (ae_of_all _ fun x => ?_)
      change ‖g x‖ * (μ {ω | x < Y ω}).toReal = ∫ ω, ‖F (ω, x)‖ ∂μ
      simp_rw [hnorm x, integral_indicator (hs x), setIntegral_const, smul_eq_mul]
      exact mul_comm _ _
  have h₁ (ω : Ω) : (∫ x in Iio (Y ω), g x ∂volume) = ∫ x, F (ω,x) := by
    rw [← integral_indicator measurableSet_Iio]
    rfl
  have h₂ (x : ℝ) : (∫ ω, F (ω,x) ∂μ) = (μ {ω | x < Y ω}).toReal • g x := by
    change (∫ ω, ({ω | x < Y ω} : Set Ω).indicator (fun _ => g x) ω ∂μ) = _
    rw [integral_indicator (hs x), setIntegral_const, Measure.real_def]
  refine ⟨hF.integral_prod_left.congr (ae_of_all _ fun x => (h₁ x).symm), ?_⟩
  exact (integral_congr_ae (ae_of_all _ h₁)).trans
    ((integral_integral_swap (f := fun ω x => F (ω,x)) hF).trans
      (integral_congr_ae (ae_of_all _ h₂)))

theorem affine_scaled_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ)
    {k C : ℝ} (hT : Tendsto (fun x : ℝ => x^k * (μ {w | x < Z w}).toReal) atTop (𝓝 C))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun a : ℝ => a^(-k) * (μ {w | x < a*Z w}).toReal) (𝓝[>] (0:ℝ)) (𝓝 (x^(-k)*C)) := by
  have ha := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hx
  have ha' : Tendsto (fun a : ℝ => x/a) (𝓝[>] (0:ℝ)) atTop := by simpa [div_eq_mul_inv] using ha
  have h := (hT.comp ha').const_mul (x^(-k))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a hA
  have ha0 : 0 < a := hA
  have hs : {w | x < a*Z w} = {w | x/a < Z w} := by
    ext w
    simp only [mem_ofPred_eq, div_lt_iff₀ ha0, mul_comm a (Z w)]
  change x^(-k)*((x/a)^k*(μ {w | x/a < Z w}).toReal) =
    a^(-k)*(μ {w | x < a*Z w}).toReal
  rw [hs,← mul_assoc,Real.div_rpow hx.le ha0.le,← mul_div_assoc,← Real.rpow_add hx,
    show -k+k=0 by ring,Real.rpow_zero,Real.rpow_neg ha0.le,one_div]

theorem affine_scaled_tail_cap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ)
    {k K : ℝ} (hB : ∀ x > 0, (μ {w | x < Z w}).toReal ≤ K*x^(-k))
    {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    a^(-k)*(μ {w | x < a*Z w}).toReal ≤ K*x^(-k) := by
  have hs : {w | x < a*Z w} = {w | x/a < Z w} := by
    ext w
    simp only [mem_ofPred_eq, div_lt_iff₀ ha, mul_comm a (Z w)]
  rw [hs]
  calc
    _ ≤ a^(-k)*(K*(x/a)^(-k)) :=
      mul_le_mul_of_nonneg_left (hB _ (div_pos hx ha)) (Real.rpow_nonneg ha.le _)
    _ = _ := by
      rw [Real.div_rpow hx.le ha.le]
      field_simp [(Real.rpow_pos_of_pos ha (-k)).ne']

/-- Transfer an actual affine tail limit to varying Banach-valued derivative
tests. No first absolute moment of the derivative over the full line is needed. -/
theorem affine_derivative_limit {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ) (hZ : Measurable Z)
    {k C K : ℝ} (hK : 0 ≤ K)
    (hT : Tendsto (fun x : ℝ => x^k * (μ {w | x < Z w}).toReal) atTop (𝓝 C))
    (hB : ∀ x > 0, (μ {w | x < Z w}).toReal ≤ K*x^(-k))
    (g : ℝ → ℝ → E) (g0 : ℝ → E) (F : ℝ → ℝ → E)
    (mG : ∀ᶠ a in 𝓝[>] (0:ℝ), Measurable (g a))
    (hG0 : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x ≤ 0, g a x = 0)
    (hG : ∀ x > 0, Tendsto (fun a => g a x) (𝓝[>] (0:ℝ)) (𝓝 (g0 x)))
    (H : ℝ → ℝ) (hH : Integrable H) (hH0 : ∀ x, 0 ≤ H x)
    (hEnv : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x > 0, ‖g a x‖*x^(-k) ≤ H x)
    (hF : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᵐ w ∂μ, F a (a*Z w) = ∫ x in Iio (a*Z w), g a x) :
    Tendsto (fun a : ℝ => a^(-k) • ∫ w, F a (a*Z w) ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in Ioi (0:ℝ), (x^(-k)*C) • g0 x)) := by
  let P (a x : ℝ) := (μ {w | x < a*Z w}).toReal
  have hP (a : ℝ) : Measurable (P a) :=
    (measurable_measure_prodMk_left (ν := μ) (s := {z : ℝ × Ω | z.1 < a*Z z.2})
      (measurableSet_lt measurable_fst (measurable_const.mul (hZ.comp measurable_snd)))).ennreal_toReal
  have hEnv' : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x,
      (a^(-k) * P a x) * ‖g a x‖ ≤ K*H x := by
    filter_upwards [hG0,hEnv,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a h0 hE ha x
    have ha0 : 0 < a := ha
    rcases le_or_gt x 0 with hx | hx
    · rw [h0 _ hx,norm_zero,mul_zero]
      exact mul_nonneg hK (hH0 x)
    · calc
        _ ≤ (K*x^(-k))*‖g a x‖ :=
          mul_le_mul_of_nonneg_right (affine_scaled_tail_cap μ Z hB ha0 hx) (norm_nonneg _)
        _ = K*(‖g a x‖*x^(-k)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hE x hx) hK
  let goal : ℝ → E := (Ioi (0:ℝ)).indicator (fun x => (x^(-k)*C) • g0 x)
  have hi : Tendsto (fun a : ℝ => ∫ x, (a^(-k)*P a x) • g a x)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x, goal x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => K*H x)
    · filter_upwards [mG] with a ha
      exact ((measurable_const.mul (hP a)).smul ha).aestronglyMeasurable
    · filter_upwards [hEnv',self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a ha ha0
      apply ae_of_all
      intro x
      rw [norm_smul,Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (show 0 < a from ha0).le _) ENNReal.toReal_nonneg)]
      exact ha x
    · exact hH.const_mul K
    · apply ae_of_all
      intro x
      rcases le_or_gt x 0 with hx | hx
      · unfold goal
        rw [indicator_of_notMem (fun h => hx.not_gt h)]
        apply tendsto_const_nhds.congr'
        filter_upwards [hG0] with a hg
        rw [hg x hx,smul_zero]
      · unfold goal
        rw [indicator_of_mem hx]
        exact (affine_scaled_tail μ Z hT hx).smul (hG x hx)
  rw [integral_indicator measurableSet_Ioi] at hi
  refine hi.congr' ?_
  filter_upwards [mG,hF,hEnv',self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a mg hg hE ha
  have ha0 : 0 < a := ha
  have hA := Real.rpow_pos_of_pos ha0 (-k)
  have hI : Integrable (fun x => ‖g a x‖ * P a x) := by
    refine ((hH.const_mul K).div_const (a^(-k))).mono' ((mg.norm.mul (hP a)).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    change ‖‖g a x‖ * P a x‖ ≤ K*H x/a^(-k)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg),le_div_iff₀ hA]
    exact (le_of_eq (by ring)).trans (hE x)
  rw [integral_congr_ae hg,
    (weighted_layer_cake μ (fun w => a*Z w) (measurable_const.mul hZ) (g a) mg
      (fun x _ => measure_ne_top μ _) hI).2,← integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => (smul_smul _ _ _).symm)

end RareVectorTailTest
