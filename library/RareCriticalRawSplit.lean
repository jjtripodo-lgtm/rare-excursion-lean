module

public import RareCriticalDeletionError
public import RareHeavyRawSplit

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace RareHeavyRawSplit
open RareBlockCentered
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
theorem raw_of_uncentred_limit_critical
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Γ) [IsProbabilityMeasure ν]
    {K C KL LL ell Ctail : ℝ} (hK : 0≤K) (hC : 0≤C) (hell : ell<0)
    (Z : Ω → ℝ) (mZ : Measurable Z) (hZ : ∀ᵐ w ∂μ, 0≤Z w) (hIZ : Integrable Z μ)
    (hz : ∫ w, (Z w-1) ∂μ = 0)
    (htail : Tendsto (fun x : ℝ => x^(2:ℝ)*(μ {w | x<Z w}).toReal) atTop (𝓝 Ctail))
    (hB : ∀ x > 0, (μ {w | x < Z w}).toReal ≤ K*x^(-(2:ℝ)))
    (G : Γ → ℝ) (hG : ∀ v, 0≤G v) (hIG : Integrable G ν)
    (T b : ℝ → Γ → ℝ) (mb : ∀ a, Measurable (b a))
    (hIb : ∀ᶠ a in 𝓝[>] (0:ℝ), Integrable (b a) ν)
    (hIT : ∀ᶠ a in 𝓝[>] (0:ℝ), Integrable (T a) ν)
    (hT : ∀ a v, 0≤T a v ∧ T a v≤G v)
    (hfloor : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ v, ell≤b a v-a)
    (hsmall : Tendsto (fun a : ℝ => ∫ v, min 1 |b a v| ∂ν) (𝓝[>] (0:ℝ)) (𝓝 0))
    (g g₁ g₂ g₃ : ℝ → ℂ) (mg : Measurable g) (mg₁ : Measurable g₁)
    (hGrow : ∀ x, ‖g x‖ ≤ KL+LL*|x|) (hzero : g₁ 0 = 0)
    (hd₀ : ∀ x ≥ ell, HasDerivAt g (g₁ x) x)
    (hd₁ : ∀ x ≥ ell, HasDerivAt g₁ (g₂ x) x)
    (hd₂ : ∀ x ≥ ell, HasDerivAt g₂ (g₃ x) x)
    (hb₁ : ∀ x ≥ ell, ‖g₁ x‖ ≤ C)
    (hb₂ : ∀ x ≥ ell, ‖g₂ x‖ ≤ C)
    (hb₃ : ∀ x ≥ ell, ‖g₃ x‖ ≤ C)
    (z : ℂ)
    (hMain : Tendsto (fun a : ℝ => ∫ v, (RareCriticalInnovation.ρ a)⁻¹ • (∫ w,
       uncentred g a (Z w) (T a v) ∂μ) ∂ν) (𝓝[>] (0:ℝ)) (𝓝 z)) :
    Tendsto (fun a : ℝ => ∫ v, (RareCriticalInnovation.ρ a)⁻¹ • (∫ w,
       raw g a (Z w) (b a v) (T a v) ∂μ) ∂ν) (𝓝[>] (0:ℝ)) (𝓝 z) := by
  have hhfloor : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ v, ell≤b a v := by
    filter_upwards [hfloor,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a ha hp v
    have hp0 : 0 < a := hp
    linarith [ha v]
  have hIG' : Integrable (fun v => 1+G v) ν := (integrable_const (1:ℝ)).add hIG
  have hDrift := RareDeletionError.centered_shift_error_critical μ ν Z mZ hZ hK hC htail hB
    G hG (hIG'.const_mul _) T b mb hT hell.le hhfloor hsmall g g₁ g₂ g₃ hd₀ hd₁ hd₂ hb₁ hb₂ hb₃
  have hUnit := RareDeletionError.normalized_unit_product_error_critical μ ν Z hZ hIZ G hIG'
    (fun a v w => unitError g g₁ a (Z w) (b a v) (T a v)) (C := C) (by
      filter_upwards [hfloor,hhfloor,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a ha hb hp v
      have hp0 : 0<a := hp
      filter_upwards [hZ] with w hw
      let s := (a*Z w)*(1+T a v)
      have hs : 0≤s := by have hp := (hT a v).1; dsimp only [s]; positivity
      have hsFloor : ell≤b a v+s-a := by linarith [ha v]
      have h := unit_centering_error (g := g) (b := b a v) (s := s) (ε := a)
        (hb v) hp0.le hs hC hsFloor
        hd₀ hd₁ hb₂
      change ‖unitError g g₁ a (Z w) (b a v) (T a v)‖ ≤ _
      calc
        _ ≤ C*a*(a+s) := h
        _ ≤ _ := by
          dsimp only [s]
          have hq := mul_le_mul_of_nonneg_left (hT a v).2 hw
          have hq' := mul_le_mul_of_nonneg_left hq (mul_nonneg hC (sq_nonneg a))
          nlinarith)
  have hAll := (hMain.add hUnit).add hDrift
  rw [add_zero,add_zero] at hAll
  refine hAll.congr' ?_
  filter_upwards [hIb,hIT,hhfloor] with a hb ht hf
  obtain ⟨hb',hm,hu,hd⟩ := errors_integrable μ ν g g₁ mg mg₁ hGrow Z (b a) (T a) hIZ hb ht
    (fun v => hb₁ _ (hf v)) a
  have he := normalized_raw_split (k := 0) μ ν g g₁ hzero Z (b a) (T a) hz
    (hIZ.sub (integrable_const 1)) hb' hm hu hd
  simp only [neg_zero,Real.rpow_zero,one_smul] at he
  repeat rw [integral_smul]
  rw [he,smul_add,smul_add]
  rfl


end RareHeavyRawSplit
end
