module

public import RareHeavyWordJoin
public import RareDeletionError

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace RareHeavyRawSplit
open RareBlockCentered
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

def raw (g : ℝ → ℂ) (a z b t : ℝ) : ℂ :=
  g (b+a*(z*(1+t)-1))-g (b+a*z*t)

def uncentred (g : ℝ → ℂ) (a z t : ℝ) : ℂ :=
  g ((1+t)*(a*z))-g (t*(a*z))

def unitError (g g₁ : ℝ → ℂ) (a z b t : ℝ) : ℂ :=
  g (b+(a*z)*(1+t)-a)-g (b+(a*z)*(1+t))+a • g₁ b

def driftError (g g₁ : ℝ → ℂ) (a z b t : ℝ) : ℂ :=
  D g g₁ b (a*z) t-D g g₁ 0 (a*z) t

theorem raw_decompose (g g₁ : ℝ → ℂ) (hg₁ : g₁ 0 = 0) (a z b t : ℝ) :
    raw g a z b t = (uncentred g a z t+unitError g g₁ a z b t)+
      (driftError g g₁ a z b t+(a*(z-1)) • g₁ b) := by
  unfold raw uncentred unitError driftError D
  rw [hg₁,smul_zero,sub_zero,zero_add,zero_add,
    show b+a*(z*(1+t)-1)=b+a*z*(1+t)-a by ring,
    show (1+t)*(a*z)=a*z*(1+t) by ring, show t*(a*z)=a*z*t by ring,
    mul_sub, mul_one,sub_smul]
  abel

theorem normalized_raw_split
    (μ : Measure Ω) (ν : Measure Γ) [SFinite μ] [SFinite ν]
    {k a : ℝ}
    (g g₁ : ℝ → ℂ) (hg₁ : g₁ 0 = 0)
    (Z : Ω → ℝ) (b t : Γ → ℝ) (hz : ∫ w, (Z w-1) ∂μ = 0)
    (hIZ : Integrable (fun w => Z w-1) μ) (hIb : Integrable (fun v => g₁ (b v)) ν)
    (hIm : Integrable (fun p : Ω × Γ => uncentred g a (Z p.1) (t p.2)) (μ.prod ν))
    (hIu : Integrable (fun p : Ω × Γ => unitError g g₁ a (Z p.1) (b p.2) (t p.2)) (μ.prod ν))
    (hId : Integrable (fun p : Ω × Γ => driftError g g₁ a (Z p.1) (b p.2) (t p.2)) (μ.prod ν)) :
    (∫ v, a^(-k) • (∫ w, raw g a (Z w) (b v) (t v) ∂μ) ∂ν) =
      ((∫ v, a^(-k) • (∫ w, uncentred g a (Z w) (t v) ∂μ) ∂ν)+
       (∫ v, a^(-k) • (∫ w, unitError g g₁ a (Z w) (b v) (t v) ∂μ) ∂ν))+
        (∫ v, a^(-k) • (∫ w, driftError g g₁ a (Z w) (b v) (t v) ∂μ) ∂ν) := by
  let M (p : Ω × Γ) := uncentred g a (Z p.1) (t p.2)
  let U (p : Ω × Γ) := unitError g g₁ a (Z p.1) (b p.2) (t p.2)
  let D (p : Ω × Γ) := driftError g g₁ a (Z p.1) (b p.2) (t p.2)
  let C (p : Ω × Γ) := (a*(Z p.1-1)) • g₁ (b p.2)
  let R (p : Ω × Γ) := raw g a (Z p.1) (b p.2) (t p.2)
  have he : R = (M+U)+(D+C) := funext fun _ => raw_decompose g g₁ hg₁ _ _ _ _
  have hIC : Integrable C (μ.prod ν) := (hIZ.const_mul a).smul_prod hIb
  have hIR : Integrable R (μ.prod ν) := by rw [he]; exact (hIm.add hIu).add (hId.add hIC)
  have hc : (∫ p, C p ∂(μ.prod ν)) = 0 := RareRawBlock.free_centering μ ν Z (fun v => g₁ (b v)) a hz
  repeat rw [integral_smul]
  change a^(-k) • (∫ v, ∫ w, R (w,v) ∂μ ∂ν) =
    (a^(-k) • (∫ v, ∫ w, M (w,v) ∂μ ∂ν) + a^(-k) • (∫ v, ∫ w, U (w,v) ∂μ ∂ν)) +
      a^(-k) • (∫ v, ∫ w, D (w,v) ∂μ ∂ν)
  rw [← integral_prod_symm R hIR,← integral_prod_symm M hIm,← integral_prod_symm U hIu,
    ← integral_prod_symm D hId, he, integral_add' (hIm.add hIu) (hId.add hIC),
    integral_add' hIm hIu,integral_add' hId hIC,hc,add_zero]
  rw [smul_add,smul_add]

end RareHeavyRawSplit


namespace RareHeavyRawSplit
open RareBlockCentered
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

private theorem integrable_linear {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsFiniteMeasure μ] (g : ℝ → ℂ) (mg : Measurable g) {K L : ℝ}
    (h : ∀ x, ‖g x‖ ≤ K+L*|x|) (f : Ξ → ℝ) (hf : Integrable f μ) :
    Integrable (fun w => g (f w)) μ := by
  apply ((integrable_const K).add (hf.norm.const_mul L)).mono'
    (mg.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
  exact ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using h (f w)

theorem errors_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Γ) [IsProbabilityMeasure ν] (g g₁ : ℝ → ℂ)
    (mg : Measurable g) (mg₁ : Measurable g₁)
    {K L C : ℝ} (h : ∀ x, ‖g x‖ ≤ K+L*|x|)
    (Z : Ω → ℝ) (b t : Γ → ℝ) (hZ : Integrable Z μ)
    (hb : Integrable b ν) (ht : Integrable t ν)
    (hg' : ∀ v, ‖g₁ (b v)‖ ≤ C) (a : ℝ) :
    Integrable (fun v => g₁ (b v)) ν ∧
    Integrable (fun p : Ω × Γ => uncentred g a (Z p.1) (t p.2)) (μ.prod ν) ∧
    Integrable (fun p : Ω × Γ => unitError g g₁ a (Z p.1) (b p.2) (t p.2)) (μ.prod ν) ∧
    Integrable (fun p : Ω × Γ => driftError g g₁ a (Z p.1) (b p.2) (t p.2)) (μ.prod ν) := by
  have hiZ := hZ.const_mul a
  have hps : Integrable (fun p : Ω × Γ => (a*Z p.1)*(1+t p.2)) (μ.prod ν) :=
    hiZ.mul_prod ((integrable_const (1:ℝ)).add ht)
  have hpt : Integrable (fun p : Ω × Γ => (a*Z p.1)*(t p.2)) (μ.prod ν) :=
    hiZ.mul_prod ht
  have hpb : Integrable (fun p : Ω × Γ => b p.2) (μ.prod ν) := hb.comp_snd μ
  have b₁ : Integrable (fun v => g₁ (b v)) ν :=
    (integrable_const C).mono' (mg₁.comp_aemeasurable hb.aemeasurable).aestronglyMeasurable
       (ae_of_all _ hg')
  have hG := integrable_linear (μ.prod ν) g mg h
  have hb₁ : Integrable (fun p : Ω × Γ => a • g₁ (b p.2)) (μ.prod ν) :=
    Integrable.smul a (b₁.comp_snd μ)
  have hps' : Integrable (fun p : Ω × Γ => g ((1+t p.2)*(a*Z p.1))) (μ.prod ν) := by
    simpa [mul_comm] using hG _ hps
  have hpt' : Integrable (fun p : Ω × Γ => g ((t p.2)*(a*Z p.1))) (μ.prod ν) := by
    simpa [mul_comm] using hG _ hpt
  refine ⟨b₁,hps'.sub hpt',?_,?_⟩
  · exact (((hG _ ((hpb.add hps).sub (integrable_const a))).sub (hG _ (hpb.add hps))).add hb₁)
  · have hs1 : Integrable (fun p : Ω × Γ => (a*Z p.1) • g₁ (b p.2)) (μ.prod ν) :=
      hiZ.smul_prod b₁
    have hs0 : Integrable (fun p : Ω × Γ => (a*Z p.1) • g₁ 0) (μ.prod ν) :=
      hiZ.smul_prod (integrable_const _)
    have hD1 : Integrable (fun p : Ω × Γ => D g g₁ (b p.2) (a*Z p.1) (t p.2)) (μ.prod ν) :=
       ((hG _ (hpb.add hps)).sub (hG _ (hpb.add hpt))).sub hs1
    have hD0 : Integrable (fun p : Ω × Γ => D g g₁ 0 (a*Z p.1) (t p.2)) (μ.prod ν) := by
      simpa only [D,zero_add,Pi.sub_def] using ((hG _ hps).sub (hG _ hpt)).sub hs0
    exact hD1.sub hD0

end RareHeavyRawSplit



namespace RareHeavyRawSplit
open RareBlockCentered
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

theorem raw_of_uncentred_limit
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Γ) [IsProbabilityMeasure ν]
    {k K C KL LL ell : ℝ} (hk1 : 1<k) (hk2 : k<2) (hK : 0≤K) (hC : 0≤C) (hell : ell<0)
    (Z : Ω → ℝ) (mZ : Measurable Z) (hZ : ∀ᵐ w ∂μ, 0≤Z w) (hIZ : Integrable Z μ)
    (hz : ∫ w, (Z w-1) ∂μ = 0)
    (hB : ∀ x > 0, (μ {w | x < Z w}).toReal ≤ K*x^(-k))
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
    (hMain : Tendsto (fun a : ℝ => ∫ v, a^(-k) • (∫ w,
       uncentred g a (Z w) (T a v) ∂μ) ∂ν) (𝓝[>] (0:ℝ)) (𝓝 z)) :
    Tendsto (fun a : ℝ => ∫ v, a^(-k) • (∫ w,
       raw g a (Z w) (b a v) (T a v) ∂μ) ∂ν) (𝓝[>] (0:ℝ)) (𝓝 z) := by
  have hhfloor : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ v, ell≤b a v := by
    filter_upwards [hfloor,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a ha hp v
    have hp0 : 0 < a := hp
    linarith [ha v]
  have hIG' : Integrable (fun v => 1+G v) ν := (integrable_const (1:ℝ)).add hIG
  have hDrift := RareDeletionError.centered_shift_error μ ν Z mZ hZ hk1 hk2 hK hC hB
    G hG (hIG'.const_mul _) T b mb hT hell.le hhfloor hsmall g g₁ g₂ g₃ hd₀ hd₁ hd₂ hb₁ hb₂ hb₃
  have hUnit := RareDeletionError.normalized_unit_product_error μ ν hk2 Z hZ hIZ G hIG'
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
  exact (normalized_raw_split (k := k) μ ν g g₁ hzero Z (b a) (T a) hz
    (hIZ.sub (integrable_const 1)) hb' hm hu hd).symm

end RareHeavyRawSplit

end
