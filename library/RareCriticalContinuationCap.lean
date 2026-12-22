module

public import RareCriticalInnovation

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace RareCriticalInnovation
variable {Ω : Type*} [MeasurableSpace Ω]

theorem critical_uniform_cap
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (mZ : Measurable Z) (hZ : ∀ᵐ w ∂μ, 0≤Z w)
    {C K : ℝ} (hK : 0≤K)
    (ht : Tendsto (fun x : ℝ => x^(2:ℝ)*(μ {w | x<Z w}).toReal) atTop (𝓝 C))
    (hB : ∀ x>0, (μ {w | x<Z w}).toReal≤K*x^(-(2:ℝ))) :
    ∀ᶠ a in 𝓝[>] (0:ℝ),
      Integrable (fun w => (a*Z w)*min 1 (a*Z w)) μ ∧
      (ρ a)⁻¹*(∫ w, (a*Z w)*min 1 (a*Z w) ∂μ) ≤ (1+|2*C| +5*K) := by
  let P (a : ℝ) (w : Ω) : ℝ := min ((a*Z w)^2) 1
  let E (a : ℝ) (w : Ω) : ℝ := if a*Z w≤1 then (a*Z w)^3 else a*Z w
  have hCapLim := ExcursionCappedMoment.cap_power_small_t μ Z mZ hZ
    (show (0:ℝ)<2 by norm_num) ht
  have hP : Tendsto (fun a : ℝ => (ρ a)⁻¹*(∫ w, P a w ∂μ)) (𝓝[>] (0:ℝ)) (𝓝 (2*C)) := by
    simpa only [ρ,P,Real.rpow_two,div_eq_mul_inv,mul_comm] using hCapLim
  have hpb : ∀ᶠ a : ℝ in 𝓝[>] 0, (ρ a)⁻¹*(∫ w, P a w ∂μ)<1+|2*C| :=
    hP (Iio_mem_nhds ((le_abs_self (2*C)).trans_lt (by linarith : |2*C| < 1+|2*C|)))
  have hLog : ∀ᶠ a : ℝ in 𝓝[>] 0, 1≤Real.log a⁻¹ := RareBlockBudgets.log_tends.eventually_ge_atTop 1
  filter_upwards [hpb,hLog,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a hpb' hLog' ha
  have ha0 : 0<a := ha
  have hI : Integrable (P a) μ :=
    (integrable_const (1:ℝ)).mono' ((mZ.const_mul a).pow_const 2 |>.min measurable_const).aestronglyMeasurable
      (ae_of_all _ fun w => by
        change ‖min ((a*Z w)^2) 1‖≤1
        rw [Real.norm_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
        exact min_le_right ..)
  obtain ⟨hIE,hEb⟩ := tail_cap Z mZ hZ hK ha0 hB
  have hDom : ∀ᵐ w ∂μ, (a*Z w)*min 1 (a*Z w)≤P a w+E a w := by
    filter_upwards [hZ] with w hw
    have hn : 0≤a*Z w := mul_nonneg ha0.le hw
    rcases le_or_gt (a*Z w) 1 with h | h
    · rw [min_eq_right h]
      dsimp only [P,E]
      rw [min_eq_left (by nlinarith : (a*Z w)^2≤1),ite_eq_left h,←pow_two]
      exact le_add_of_nonneg_right (pow_nonneg hn 3)
    · rw [min_eq_left h.le,mul_one]
      dsimp only [P,E]
      rw [min_eq_right (by nlinarith : 1≤(a*Z w)^2),ite_eq_right h.not_ge]
      linarith
  have hDom' : Integrable (fun w => (a*Z w)*min 1 (a*Z w)) μ := by
    apply (hI.add hIE).mono' (((mZ.const_mul a).mul (measurable_const.min (mZ.const_mul a))).aestronglyMeasurable)
    filter_upwards [hZ,hDom] with w hw hh
    have hn : 0≤a*Z w := mul_nonneg ha0.le hw
    change ‖(a*Z w)*min 1 (a*Z w)‖≤P a w+E a w
    rw [Real.norm_of_nonneg (mul_nonneg hn (le_min zero_le_one hn))]
    exact hh
  refine ⟨hDom',?_⟩
  have hp : 0 < ρ a := by dsimp [ρ]; positivity
  have hSmall : (ρ a)⁻¹*(∫ w, E a w ∂μ) ≤ 5*K := by
    calc
      _ ≤ (ρ a)⁻¹*(5*K*a^2) := mul_le_mul_of_nonneg_left hEb (inv_nonneg.mpr hp.le)
      _ = (5*K)*(Real.log a⁻¹)⁻¹ := by dsimp only [ρ]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hLog')
  calc
    _ ≤ (ρ a)⁻¹ * (∫ w, P a w+E a w ∂μ) :=
      mul_le_mul_of_nonneg_left
        (integral_mono_ae hDom' (hI.add hIE) hDom) (inv_nonneg.mpr hp.le)
    _ = (ρ a)⁻¹*(∫ w, P a w ∂μ)+(ρ a)⁻¹*(∫ w, E a w ∂μ) := by rw [integral_add hI hIE,mul_add]
    _ ≤ _ := by linarith

end RareCriticalInnovation
