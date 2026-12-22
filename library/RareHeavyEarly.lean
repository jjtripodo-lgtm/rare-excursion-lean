module

public import RareHeavyActualDeletion

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace RareHeavyEarly
open RareHeavyRawSplit RareBlockCentered
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

theorem norm_prod_bound (μ : Measure Ω) (ν : Measure Γ)
    {s K : ℝ} (hs : 0≤s)
    (G : Γ → ℝ) (hG : ∀ v, 0≤G v) (hIG : Integrable G ν)
    (P : Ω → ℝ) (hIP : Integrable P μ) (hTop : s*(∫ w, P w ∂μ)≤K)
    (E : Γ → Ω → ℂ) (hE : ∀ v, ∀ᵐ w ∂μ, ‖E v w‖≤G v*P w) :
    ‖∫ v, s • (∫ w, E v w ∂μ) ∂ν‖ ≤ K*(∫ v, G v ∂ν) := by
  rw [←integral_const_mul]
  apply norm_integral_le_of_norm_le (hIG.const_mul K)
  apply ae_of_all
  intro v
  rw [norm_smul,Real.norm_of_nonneg hs]
  calc
    _ ≤ s*(∫ w, G v*P w ∂μ) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (hIP.const_mul _) (hE v)) hs
    _ = (s*(∫ w, P w ∂μ))*G v := by rw [integral_const_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hTop (hG v)

/-- Uniform all-index bound on the normalized *centred* term, so the
bounded early prefix in the telescoping average may be discarded. -/
theorem centered_uniform
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Γ) [IsProbabilityMeasure ν]
    (Z : Ω → ℝ) (mZ : Measurable Z) (hZ : ∀ᵐ w ∂μ, 0 ≤ Z w)
    {k K C ell a : ℝ} (hk1 : 1<k) (hk2 : k<2) (hK : 0≤K) (hC : 0≤C) (ha : 0<a)
    (hB : ∀ x > 0, (μ {w | x < Z w}).toReal ≤ K*x^(-k))
    (G : Γ → ℝ) (hG : ∀ v, 0≤G v) (hIG : Integrable G ν)
    (b T : Γ → ℝ) (hb : ∀ v, ell≤b v) (hT : ∀ v, 0≤T v ∧ T v≤G v)
    (g g₁ g₂ : ℝ → ℂ) (hd₀ : ∀ x ≥ ell, HasDerivAt g (g₁ x) x)
    (hd₁ : ∀ x ≥ ell, HasDerivAt g₁ (g₂ x) x)
    (hb₁ : ∀ x ≥ ell, ‖g₁ x‖ ≤ C) (hb₂ : ∀ x ≥ ell, ‖g₂ x‖ ≤ C) :
    ‖∫ v, a^(-k) • (∫ w, D g g₁ (b v) (a*Z w) (T v) ∂μ) ∂ν‖ ≤
      (K*(2/(2-k)+k/(k-1)))*(∫ v, 2*C*(1+G v) ∂ν) := by
  have hCap := RareHeavyCap.cap_bound μ Z mZ hZ hk1 hk2 hK ha hB
  apply norm_prod_bound μ ν (Real.rpow_nonneg ha.le _)
    (fun v => 2*C*(1+G v)) (fun v => mul_nonneg (by positivity) (add_nonneg zero_le_one (hG v)))
    (((integrable_const (1:ℝ)).add hIG).const_mul _) _ hCap.1 hCap.2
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
    _ ≤ 2*C*(a*Z w)*min 1 ((a*Z w)*(1+T v)) :=
      centered_block_bound (hb v) hx ht.1 hC hd₀ hd₁ hb₁ hb₂
    _ ≤ 2*C*(a*Z w)*((1+G v)*min 1 (a*Z w)) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

end RareHeavyEarly


namespace RareHeavyEarly
open RareHeavyRawSplit RareBlockCentered
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

-- Bounded budget for the three independent pointwise envelopes.
set_option maxHeartbeats 500000 in
theorem raw_uniform
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Γ) [IsProbabilityMeasure ν]
    (Z : Ω → ℝ) (mZ : Measurable Z) (hZ : ∀ᵐ w ∂μ, 0 ≤ Z w)
    (hIZ : Integrable Z μ) (hz : (∫ w, Z w-1 ∂μ)=0)
    {k K C KL LL ell a : ℝ} (hk1 : 1<k) (hk2 : k<2) (hK : 0≤K) (hC : 0≤C)
    (ha : 0<a) (ha1 : a≤1) (hell : ell≤0)
    (hB : ∀ x > 0, (μ {w | x < Z w}).toReal ≤ K*x^(-k))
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
    ‖∫ v, a^(-k) • (∫ w, raw g a (Z w) (b v) (T v) ∂μ) ∂ν‖ ≤
      (K*(2/(2-k)+k/(k-1)))*(∫ v, 2*C*(1+G v) ∂ν) +
        (C*(∫ w, 1+Z w ∂μ))*(∫ v, (1+G v) ∂ν) +
      (K*(2/(2-k)+k/(k-1)))*(∫ v, 4*C*(1+G v) ∂ν) := by
  have hb' (v : Γ) : ell≤b v := by linarith [hb v]
  have hG' : Integrable (fun v => 1+G v) ν := (integrable_const (1:ℝ)).add hIG
  have hIZ' : Integrable (fun w => 1+Z w) μ := (integrable_const (1:ℝ)).add hIZ
  obtain ⟨hIb',hiM,hiU,hiD⟩ := errors_integrable μ ν g g₁ mg mg₁ hGrow Z b T hIZ hIb hIT
    (fun v => hb₁ _ (hb' v)) a
  rw [normalized_raw_split (k := k) μ ν g g₁ hzero Z b T hz
    (hIZ.sub (integrable_const 1)) hIb' hiM hiU hiD]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    apply add_le_add
    · have h := centered_uniform μ ν Z mZ hZ hk1 hk2 hK hC ha hB G hG hIG
        (fun _ => 0) T (fun _ => hell) hT g g₁ g₂ hd₀ hd₁ hb₁ hb₂
      simp only [D,zero_add,hzero,smul_zero,sub_zero] at h
      simpa only [uncentred,mul_comm (1+T _),mul_comm (T _)] using h
    · apply norm_prod_bound μ ν (Real.rpow_nonneg ha.le _)
        (fun v => 1+G v) (fun v => add_nonneg zero_le_one (hG v)) hG'
        (fun w => (C*a^2)*(1+Z w)) (hIZ'.const_mul _)
      · rw [integral_const_mul,←mul_assoc,←Real.rpow_two a,mul_left_comm,←Real.rpow_add ha]
        have hp : a^(-k+2)≤1 := Real.rpow_le_one ha.le ha1 (by linarith)
        have hP : 0≤(∫ w, 1+Z w ∂μ) :=
          integral_nonneg_of_ae (hZ.mono fun _ hw => add_nonneg zero_le_one hw)
        calc
          _ = (C*(∫ w, 1+Z w ∂μ))*a^(-k+2) := by ring
          _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hC hP) hp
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
  · have hCap := RareHeavyCap.cap_bound μ Z mZ hZ hk1 hk2 hK ha hB
    apply norm_prod_bound μ ν (Real.rpow_nonneg ha.le _)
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
