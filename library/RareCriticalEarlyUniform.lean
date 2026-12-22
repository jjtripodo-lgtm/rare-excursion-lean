module

public import RareCriticalActualDeletion
public import RareHeavyEarly

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace RareHeavyEarly
open RareHeavyRawSplit RareBlockCentered
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
theorem centered_uniform_scale
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Γ) [IsProbabilityMeasure ν]
    (Z : Ω → ℝ) (_mZ : Measurable Z) (hZ : ∀ᵐ w ∂μ, 0 ≤ Z w)
    {K C ell a s : ℝ} (_hK : 0≤K) (hC : 0≤C) (_ha : 0<a) (hs : 0≤s)
    (hCap : Integrable (fun w => (a*Z w)*min 1 (a*Z w)) μ ∧
      s*(∫ w, (a*Z w)*min 1 (a*Z w) ∂μ) ≤ K)
    (G : Γ → ℝ) (hG : ∀ v, 0≤G v) (hIG : Integrable G ν)
    (b T : Γ → ℝ) (hb : ∀ v, ell≤b v) (hT : ∀ v, 0≤T v ∧ T v≤G v)
    (g g₁ g₂ : ℝ → ℂ) (hd₀ : ∀ x ≥ ell, HasDerivAt g (g₁ x) x)
    (hd₁ : ∀ x ≥ ell, HasDerivAt g₁ (g₂ x) x)
    (hb₁ : ∀ x ≥ ell, ‖g₁ x‖ ≤ C) (hb₂ : ∀ x ≥ ell, ‖g₂ x‖ ≤ C) :
    ‖∫ v, s • (∫ w, D g g₁ (b v) (a*Z w) (T v) ∂μ) ∂ν‖ ≤
      K*(∫ v, 2*C*(1+G v) ∂ν) := by
  apply norm_prod_bound μ ν hs
    (fun v => 2*C*(1+G v)) (fun v => mul_nonneg (by positivity) (add_nonneg zero_le_one (hG v)))
    (((integrable_const (1:ℝ)).add hIG).const_mul _) _ hCap.1 hCap.2
  intro v
  filter_upwards [hZ] with w hw
  have hx : 0≤a*Z w := mul_nonneg _ha.le hw
  have ht := hT v
  have hm : min 1 ((a*Z w)*(1+T v)) ≤ (1+G v)*min 1 (a*Z w) := by
    rcases le_or_gt (a*Z w) 1 with h | h
    · rw [min_eq_right h]
      exact (min_le_right ..).trans (by nlinarith [mul_le_mul_of_nonneg_left ht.2 hx])
    · rw [min_eq_left h.le,mul_one]
      exact (min_le_left ..).trans (by linarith [hG v])
  calc
    _ ≤ 2*C*(a*Z w)*min 1 ((a*Z w)*(1+T v)) :=
      centered_block_bound (hb v) hx ht.1 hC hd₀ hd₁ hb₁ hb₂
    _ ≤ 2*C*(a*Z w)*((1+G v)*min 1 (a*Z w)) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring


-- Bounded budget for the three independent pointwise envelopes.
set_option maxHeartbeats 500000 in
theorem raw_uniform_critical
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Γ) [IsProbabilityMeasure ν]
    (Z : Ω → ℝ) (mZ : Measurable Z) (hZ : ∀ᵐ w ∂μ, 0 ≤ Z w)
    (hIZ : Integrable Z μ) (hz : (∫ w, Z w-1 ∂μ)=0)
    {K C KL LL ell a : ℝ} (hK : 0≤K) (hC : 0≤C)
    (ha : 0<a) (hlog : 1≤Real.log a⁻¹) (hell : ell≤0)
    (hCap : Integrable (fun w => (a*Z w)*min 1 (a*Z w)) μ ∧
      (RareCriticalInnovation.ρ a)⁻¹*(∫ w, (a*Z w)*min 1 (a*Z w) ∂μ) ≤ K)
    (G : Γ → ℝ) (hG : ∀ v, 0≤G v) (hIG : Integrable G ν)
    (b T : Γ → ℝ) (hIb : Integrable b ν) (hIT : Integrable T ν)
    (hb : ∀ v, ell≤b v-a) (hT : ∀ v, 0≤T v ∧ T v≤G v)
    (g g₁ g₂ g₃ : ℝ → ℂ) (mg : Measurable g) (mg₁ : Measurable g₁)
    (hGrow : ∀ x, ‖g x‖ ≤ KL+LL*|x|) (hzero : g₁ 0 = 0)
    (hd₀ : ∀ x ≥ ell, HasDerivAt g (g₁ x) x)
    (hd₁ : ∀ x ≥ ell, HasDerivAt g₁ (g₂ x) x)
    (hd₂ : ∀ x ≥ ell, HasDerivAt g₂ (g₃ x) x)
    (hb₁ : ∀ x ≥ ell, ‖g₁ x‖ ≤ C)
    (hb₂ : ∀ x ≥ ell, ‖g₂ x‖ ≤ C)
    (hb₃ : ∀ x ≥ ell, ‖g₃ x‖ ≤ C) :
    ‖∫ v, (RareCriticalInnovation.ρ a)⁻¹ • (∫ w, raw g a (Z w) (b v) (T v) ∂μ) ∂ν‖ ≤
      K*(∫ v, 2*C*(1+G v) ∂ν) +
        (C*(∫ w, 1+Z w ∂μ))*(∫ v, (1+G v) ∂ν) +
      K*(∫ v, 4*C*(1+G v) ∂ν) := by
  have hb' (v : Γ) : ell≤b v := by linarith [hb v]
  have hG' : Integrable (fun v => 1+G v) ν := (integrable_const (1:ℝ)).add hIG
  have hIZ' : Integrable (fun w => 1+Z w) μ := (integrable_const (1:ℝ)).add hIZ
  obtain ⟨hIb',hiM,hiU,hiD⟩ := errors_integrable μ ν g g₁ mg mg₁ hGrow Z b T hIZ hIb hIT
    (fun v => hb₁ _ (hb' v)) a
  have hidentity := normalized_raw_split (k := 0) μ ν g g₁ hzero Z b T hz
    (hIZ.sub (integrable_const 1)) hIb' hiM hiU hiD
  simp only [neg_zero,Real.rpow_zero,one_smul] at hidentity
  have hs : 0<(RareCriticalInnovation.ρ a) := by dsimp [RareCriticalInnovation.ρ]; positivity
  have hidentity' :
      (∫ v, (RareCriticalInnovation.ρ a)⁻¹ • (∫ w, raw g a (Z w) (b v) (T v) ∂μ) ∂ν) =
      ((∫ v, (RareCriticalInnovation.ρ a)⁻¹ • (∫ w, uncentred g a (Z w) (T v) ∂μ) ∂ν)+
       (∫ v, (RareCriticalInnovation.ρ a)⁻¹ • (∫ w, unitError g g₁ a (Z w) (b v) (T v) ∂μ) ∂ν))+
        (∫ v, (RareCriticalInnovation.ρ a)⁻¹ • (∫ w, driftError g g₁ a (Z w) (b v) (T v) ∂μ) ∂ν) := by
    repeat rw [integral_smul]
    rw [hidentity,smul_add,smul_add]
  rw [hidentity']
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    apply add_le_add
    · have h := centered_uniform_scale μ ν Z mZ hZ hK hC ha (inv_nonneg.mpr hs.le) hCap G hG hIG
        (fun _ => 0) T (fun _ => hell) hT g g₁ g₂ hd₀ hd₁ hb₁ hb₂
      simp only [D,zero_add,hzero,smul_zero,sub_zero] at h
      simpa only [uncentred,mul_comm (1+T _),mul_comm (T _)] using h
    · apply norm_prod_bound μ ν (inv_nonneg.mpr hs.le)
        (fun v => 1+G v) (fun v => add_nonneg zero_le_one (hG v)) hG'
        (fun w => (C*a^2)*(1+Z w)) (hIZ'.const_mul _)
      · rw [integral_const_mul,←mul_assoc]
        have hP : 0≤(∫ w, 1+Z w ∂μ) :=
          integral_nonneg_of_ae (hZ.mono fun _ hw => add_nonneg zero_le_one hw)
        have he : (RareCriticalInnovation.ρ a)⁻¹*(C*a^2)=C*(Real.log a⁻¹)⁻¹ := by
          dsimp [RareCriticalInnovation.ρ]
          field_simp
        rw [he]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC (inv_le_one_of_one_le₀ hlog)) hP
      · intro v
        filter_upwards [hZ] with w hw
        have ht := hT v
        let s := (a*Z w)*(1+T v)
        have hs : 0≤s := by obtain ⟨h,_⟩ := ht; dsimp [s]; positivity
        have hf : ell≤b v+s-a := by linarith [hb v]
        have he := unit_centering_error (g := g) (s := s) (hb' v) ha.le hs hC hf hd₀ hd₁ hb₂
        change ‖unitError g g₁ a (Z w) (b v) (T v)‖ ≤ _
        calc
          _ ≤ C*a*(a+s) := he
          _ = (C*a^2)*(1+(1+T v)*Z w) := by dsimp [s]; ring
          _ ≤ _ := by
            have h1 := mul_le_mul_of_nonneg_left ht.2 hw
            have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC (sq_nonneg a))
            have h3 := mul_nonneg (mul_nonneg hC (sq_nonneg a)) (hG v)
            nlinarith
  · apply norm_prod_bound μ ν (inv_nonneg.mpr hs.le)
        (fun v => 4*C*(1+G v)) (fun v => mul_nonneg (by positivity) (add_nonneg zero_le_one (hG v)))
        (hG'.const_mul _) _ hCap.1 hCap.2
    intro v
    filter_upwards [hZ] with w hw
    have hx : 0≤a*Z w := mul_nonneg ha.le hw
    have ht := hT v
    have hm : min 1 ((a*Z w)*(1+T v)) ≤ (1+G v)*min 1 (a*Z w) := by
      rcases le_or_gt (a*Z w) 1 with h | h
      · rw [min_eq_right h]
        exact (min_le_right ..).trans (by nlinarith [mul_le_mul_of_nonneg_left ht.2 hx])
      · rw [min_eq_left h.le,mul_one]
        exact (min_le_left ..).trans (by linarith [hG v])
    calc
      _ ≤ (4*C*min 1 |b v| * (a*Z w))*min 1 ((a*Z w)*(1+T v)) :=
        centered_shift_bound hell (hb' v) hx ht.1 hC hd₀ hd₁ hd₂ hb₁ hb₂ hb₃
      _ ≤ (4*C*(a*Z w))*min 1 ((a*Z w)*(1+T v)) := by
        have hh := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) |b v|) (by positivity : 0≤4*C)
        rw [mul_one] at hh
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hx) (le_min zero_le_one (by
          have := ht.1
          positivity))
      _ ≤ (4*C*(a*Z w))*((1+G v)*min 1 (a*Z w)) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring


end RareHeavyEarly
end
