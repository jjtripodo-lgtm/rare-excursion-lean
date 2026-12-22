module

public import RareCriticalMovingContinuation
public import RareDeletionError

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace RareDeletionError
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

theorem scale_pos : ∀ᶠ a in 𝓝[>] (0:ℝ), 0<Real.log a⁻¹ := by
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with a ha ha'
  exact Real.log_pos ((one_lt_inv₀ (show 0<a from ha)).2 ha')

theorem scale_nonneg : ∀ᶠ a in 𝓝[>] (0:ℝ), 0≤(RareCriticalInnovation.ρ a)⁻¹ := by
  filter_upwards [scale_pos] with a ha
  dsimp [RareCriticalInnovation.ρ]
  positivity

theorem normalized_product_error_scaled (μ : Measure Ω) (ν : Measure Γ) {K : ℝ} (_hK : 0 ≤ K)
    (scale : ℝ → ℝ) (hs : ∀ᶠ a in 𝓝[>] (0:ℝ), 0≤scale a)
    (G : Γ → ℝ) (hI : Integrable G ν) (hG : ∀ v, 0 ≤ G v)
    (f : ℝ → Γ → ℝ) (hIm : ∀ a, Integrable (f a) ν)
    (hf : ∀ a v, 0 ≤ f a v ∧ f a v ≤ 1)
    (hlim : Tendsto (fun a => ∫ v, f a v ∂ν) (𝓝[>] (0:ℝ)) (𝓝 0))
    (P : ℝ → Ω → ℝ)
    (hP : ∀ᶠ a in 𝓝[>] (0:ℝ), Integrable (P a) μ ∧ scale a*(∫ w, P a w ∂μ) ≤ K)
    (E : ℝ → Γ → Ω → ℂ)
    (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ v, ∀ᵐ w ∂μ, ‖E a v w‖ ≤ (f a v*G v)*P a w) :
    Tendsto (fun a : ℝ => ∫ v, scale a • (∫ w, E a v w ∂μ) ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hz := weighted_small ν (𝓝[>] (0:ℝ)) G hI hG f hIm hf hlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun a => K*(∫ v, f a v*G v ∂ν)) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [hE,hs,hP] with a hb hsa hPa
    have hiFG : Integrable (fun v => f a v*G v) ν := by
      apply hI.mono' ((hIm a).aestronglyMeasurable.mul hI.aestronglyMeasurable)
      apply ae_of_all
      intro v
      change ‖f a v * G v‖ ≤ G v
      rw [Real.norm_of_nonneg (mul_nonneg (hf a v).1 (hG v))]
      exact mul_le_of_le_one_left (hG v) (hf a v).2
    calc
      _ ≤ ∫ v, K*(f a v*G v) ∂ν := by
        refine norm_integral_le_of_norm_le (hiFG.const_mul K) (ae_of_all _ fun v => ?_)
        rw [norm_smul,Real.norm_of_nonneg (hsa)]
        have hfg : 0 ≤ f a v*G v := mul_nonneg (hf a v).1 (hG v)
        calc
          _ ≤ scale a*(∫ w, (f a v*G v)*P a w ∂μ) :=
            mul_le_mul_of_nonneg_left
              (norm_integral_le_of_norm_le (hPa.1.const_mul _) (hb v))
              (hsa)
          _ = (scale a*(∫ w, P a w ∂μ))*(f a v*G v) := by rw [integral_const_mul]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hPa.2 hfg
      _ = K*(∫ v, f a v*G v ∂ν) := by rw [integral_const_mul]
  · simpa only [mul_zero] using hz.const_mul K

theorem centered_shift_error_critical (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Γ) [IsProbabilityMeasure ν]
    (Z : Ω → ℝ) (mZ : Measurable Z) (hZ : ∀ᵐ w ∂μ, 0 ≤ Z w)
    {K C aFloor Ctail : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (ht : Tendsto (fun x : ℝ => x^(2:ℝ)*(μ {w | x<Z w}).toReal) atTop (𝓝 Ctail))
    (hB : ∀ x > 0, (μ {w | x < Z w}).toReal ≤ K*x^(-(2:ℝ)))
    (G : Γ → ℝ) (hG : ∀ v, 0≤G v) (hIG : Integrable (fun v => 4*C*(1+G v)) ν)
    (T b : ℝ → Γ → ℝ) (mb : ∀ a, Measurable (b a))
    (hT : ∀ a v, 0≤T a v ∧ T a v≤G v)
    (hfloor0 : aFloor≤0) (hfloor : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ v, aFloor≤b a v)
    (hsmall : Tendsto (fun a : ℝ => ∫ v, min 1 |b a v| ∂ν) (𝓝[>] (0:ℝ)) (𝓝 0))
    (g g₁ g₂ g₃ : ℝ → ℂ)
    (hd₀ : ∀ x ≥ aFloor, HasDerivAt g (g₁ x) x)
    (hd₁ : ∀ x ≥ aFloor, HasDerivAt g₁ (g₂ x) x)
    (hd₂ : ∀ x ≥ aFloor, HasDerivAt g₂ (g₃ x) x)
    (hb₁ : ∀ x ≥ aFloor, ‖g₁ x‖ ≤ C)
    (hb₂ : ∀ x ≥ aFloor, ‖g₂ x‖ ≤ C)
    (hb₃ : ∀ x ≥ aFloor, ‖g₃ x‖ ≤ C) :
    Tendsto (fun a : ℝ => ∫ v, (RareCriticalInnovation.ρ a)⁻¹ • (∫ w,
      (RareBlockCentered.D g g₁ (b a v) (a*Z w) (T a v) -
       RareBlockCentered.D g g₁ 0 (a*Z w) (T a v)) ∂μ) ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine normalized_product_error_scaled (K := 1+|2*Ctail|+5*K) μ ν (by positivity)
    (fun a => (RareCriticalInnovation.ρ a)⁻¹) ?_
    (fun v => 4*C*(1+G v)) hIG (fun v => mul_nonneg (by positivity) (add_nonneg zero_le_one (hG v)))
    (fun a v => min 1 |b a v|) ?_ (fun a v => ⟨le_min zero_le_one (abs_nonneg _),min_le_left ..⟩)
    hsmall (fun a w => (a*Z w)*min 1 (a*Z w))
    (RareCriticalInnovation.critical_uniform_cap μ Z mZ hZ hK ht hB)
    _ ?_
  · exact scale_nonneg
  · intro a
    refine (integrable_const (1:ℝ)).mono' (measurable_const.min (continuous_abs.measurable.comp (mb a))).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (le_min zero_le_one (abs_nonneg _))]
    exact min_le_left ..
  · filter_upwards [hfloor,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a hf ha
    intro v
    filter_upwards [hZ] with w hw
    have hx : 0 ≤ a*Z w := mul_nonneg (le_of_lt ha) hw
    have ht := hT a v
    have hm : min 1 ((a*Z w)*(1+T a v)) ≤ (1+G v)*min 1 (a*Z w) := by
      rcases le_or_gt (a*Z w) 1 with h | h
      · rw [min_eq_right h]
        exact (min_le_right ..).trans (by nlinarith [mul_le_mul_of_nonneg_left ht.2 hx])
      · rw [min_eq_left h.le,mul_one]
        exact (min_le_left ..).trans (by linarith [hG v])
    calc
      _ ≤ (4*C*min 1 |b a v| *(a*Z w))*min 1 ((a*Z w)*(1+T a v)) :=
        RareBlockCentered.centered_shift_bound hfloor0 (hf v) hx ht.1 hC
          hd₀ hd₁ hd₂ hb₁ hb₂ hb₃
      _ ≤ (4*C*min 1 |b a v| *(a*Z w))*((1+G v)*min 1 (a*Z w)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring

theorem normalized_unit_product_error_critical
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Γ) [IsProbabilityMeasure ν]
    {C : ℝ}
    (Z : Ω → ℝ) (hZ : ∀ᵐ w ∂μ, 0≤Z w) (hIZ : Integrable Z μ)
    (G : Γ → ℝ) (hIG : Integrable (fun v => 1+G v) ν)
    (E : ℝ → Γ → Ω → ℂ)
    (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ v, ∀ᵐ w ∂μ,
      ‖E a v w‖ ≤ C*a^2*(1+(1+G v)*Z w)) :
    Tendsto (fun a : ℝ => ∫ v, (RareCriticalInnovation.ρ a)⁻¹ • (∫ w, E a v w ∂μ) ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let M := ∫ w, Z w ∂μ
  have hM : 0≤M := integral_nonneg_of_ae hZ
  let U (v : Γ) := 1+(1+G v)*M
  have hiU : Integrable U ν := (integrable_const (1:ℝ)).add (hIG.mul_const M)
  have hu (a : ℝ) (ha : 0<a) (hl : 0<Real.log a⁻¹) :
      (RareCriticalInnovation.ρ a)⁻¹*(C*a^2)=C*(Real.log a⁻¹)⁻¹ := by
    dsimp only [RareCriticalInnovation.ρ]
    field_simp
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun a => C*(Real.log a⁻¹)⁻¹*∫ v, U v ∂ν)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [hE,scale_pos,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a he hl ha
    have ha0 : 0<a := ha
    have hρ : 0 < RareCriticalInnovation.ρ a := by dsimp [RareCriticalInnovation.ρ]; positivity
    calc
      _ ≤ ∫ v, (C*(Real.log a⁻¹)⁻¹)*U v ∂ν := by
        apply norm_integral_le_of_norm_le (hiU.const_mul _)
        apply ae_of_all
        intro v
        have hIZ' : Integrable (fun w => 1+(1+G v)*Z w) μ :=
          (integrable_const (1:ℝ)).add (hIZ.const_mul _)
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
        calc
          _ ≤ (RareCriticalInnovation.ρ a)⁻¹*(∫ w, C*a^2*(1+(1+G v)*Z w) ∂μ) :=
            mul_le_mul_of_nonneg_left
              (norm_integral_le_of_norm_le (hIZ'.const_mul _) (he v))
              (inv_nonneg.mpr hρ.le)
          _ = C*(Real.log a⁻¹)⁻¹*U v := by
            rw [integral_const_mul,←mul_assoc,hu a ha0 hl,
              integral_add (integrable_const (1:ℝ)) (hIZ.const_mul _),integral_const,
              integral_const_mul]
            simp [U,M]
    _ = _ := by rw [integral_const_mul]
  · have hh := tendsto_inv_atTop_zero.comp (RareBlockBudgets.log_tends)
    simpa [RareBlockBudgets.ℓ] using (hh.const_mul C).mul_const (∫ v, U v ∂ν)


end RareDeletionError
end
