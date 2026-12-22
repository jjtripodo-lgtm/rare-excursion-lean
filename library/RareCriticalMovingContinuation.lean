module

public import RareCriticalContinuationCap
public import RareContinuationLipschitz

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace RareScaleContinuation

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

/-- Use the actual innovation test with an independent continuation evaluated by
the iterated integral; the second expectation has no independence among its constituent multipliers. -/
theorem moving_scaled {K L : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K)
    (s : ℝ → ℝ) (hs : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 ≤ s a)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Γ)
    (Z : Ω → ℝ) (mz : Measurable Z) (hz : ∀ᵐ w ∂μ, 0 ≤ Z w)
    (F : ℝ → ℝ → ℂ) (mF : Measurable (Function.uncurry F))
    (F0 : ∀ x ≥ 0, ‖F 0 x‖ ≤ L*(x*min 1 x))
    (hLip : ∀ S ≥ 0, ∀ T ≥ 0, ∀ x ≥ 0,
       ‖F T x - F S x‖ ≤ L*(x*min 1 x)*|T-S|)
    (hb : ∀ᶠ a in 𝓝[>] (0:ℝ), Integrable (fun w => (a*Z w)*min 1 (a*Z w)) μ ∧
       s a*(∫ w, (a*Z w)*min 1 (a*Z w) ∂μ) ≤ K)
    (m : ℝ → ℂ) (hf : ∀ t ≥ 0, Tendsto
       (fun a : ℝ => s a • ∫ w, F t (a*Z w) ∂μ)
       (𝓝[>] (0:ℝ)) (𝓝 (m t)))
    (T : ℝ → Γ → ℝ) (Tinf : Γ → ℝ) (mT : ∀ a, Measurable (T a))
    (hi : Integrable (fun w => 1+Tinf w) ν)
    (hdom : ∀ a w, 0 ≤ T a w ∧ T a w ≤ Tinf w)
    (hlim : ∀ᵐ w ∂ν, Tendsto (fun a => T a w) (𝓝[>] (0:ℝ)) (𝓝 (Tinf w))) :
    Tendsto (fun a : ℝ => ∫ v, s a • (∫ w, F (T a v) (a*Z w) ∂μ) ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ v, m (Tinf v) ∂ν)) := by
  let I (a t : ℝ) := s a • ∫ w, F t (a*Z w) ∂μ
  let P (a : ℝ) (w : Ω) := (a*Z w)*min 1 (a*Z w)
  have mi (a t : ℝ) : Measurable (fun w => F t (a*Z w)) :=
    mF.comp (measurable_const.prodMk (measurable_const.mul mz))
  have hnorm {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
      ‖F t x‖ ≤ (L*(1+t))*(x*min 1 x) := by
    calc
      ‖F t x‖ = ‖(F t x - F 0 x)+F 0 x‖ := by rw [sub_add_cancel]
      _ ≤ ‖F t x - F 0 x‖ + ‖F 0 x‖ := norm_add_le _ _
      _ ≤ L*(x*min 1 x)*|t-0|+L*(x*min 1 x) :=
        add_le_add (hLip 0 le_rfl t ht x hx) (F0 x hx)
      _ = _ := by rw [sub_zero,abs_of_nonneg ht]; ring
  have intF {a t : ℝ} (ha : 0 < a) (hba : Integrable (P a) μ) (ht : 0 ≤ t) :
      Integrable (fun w => F t (a*Z w)) μ :=
    (hba.const_mul (L*(1+t))).mono' (mi a t).aestronglyMeasurable
      (hz.mono fun _ hw => hnorm ht (mul_nonneg ha.le hw))
  have hbI {a t : ℝ} (ha : 0<a) (hsa : 0≤s a)
      (hba : Integrable (P a) μ) (hab : s a*(∫ w, P a w ∂μ)≤K) (ht : 0≤t) : ‖I a t‖ ≤ (L*(1+t))*K := by
    dsimp only [I]
    rw [norm_smul,Real.norm_of_nonneg (hsa)]
    calc
      _ ≤ s a * ∫ w, (L*(1+t))*P a w ∂μ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
          (hba.const_mul _) (hz.mono fun _ hw => hnorm ht (mul_nonneg ha.le hw)))
          (hsa)
      _ = (L*(1+t))*(s a*∫ w, P a w ∂μ) := by rw [integral_const_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hab (by positivity)
  have hvary {a r t : ℝ} (ha : 0<a) (hsa : 0≤s a) (hba : Integrable (P a) μ)
      (hab : s a*(∫ w, P a w ∂μ)≤K) (hr : 0≤r) (ht : 0≤t) :
      ‖I a t-I a r‖ ≤ (L*K)*|t-r| := by
    dsimp only [I]
    rw [←smul_sub,←integral_sub (intF ha hba ht) (intF ha hba hr),
      norm_smul,Real.norm_of_nonneg (hsa)]
    calc
      _ ≤ s a * ∫ w, (L*|t-r|)*P a w ∂μ := by
        apply mul_le_mul_of_nonneg_left _ (hsa)
        apply norm_integral_le_of_norm_le (hba.const_mul _)
        filter_upwards [hz] with w hw
        have h := hLip r hr t ht (a*Z w) (mul_nonneg ha.le hw)
        simpa only [P,mul_right_comm L] using h
      _ = (L*|t-r|)*(s a*∫ w, P a w ∂μ) := by rw [integral_const_mul]; ring
      _ ≤ (L*|t-r|)*K := mul_le_mul_of_nonneg_left hab (by positivity)
      _ = _ := by ring
  have hsinf (v : Γ) : 0≤Tinf v := (hdom 1 v).1.trans (hdom 1 v).2
  change Tendsto (fun a : ℝ => ∫ v, I a (T a v) ∂ν) _ _
  apply tendsto_integral_filter_of_dominated_convergence (fun v => (L*K)*(1+Tinf v))
  · apply Eventually.of_forall
    intro a
    have hprod : Measurable (fun p : Γ × Ω => F (T a p.1) (a*Z p.2)) :=
      mF.comp (((mT a).comp measurable_fst).prodMk (measurable_const.mul (mz.comp measurable_snd)))
    exact (hprod.aestronglyMeasurable.integral_prod_right' (μ := ν) (ν := μ)).const_smul (s a : ℝ)
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),hs,hb] with a ha hsa hba
    apply ae_of_all
    intro v
    have h := hbI (show 0 < a from ha) hsa hba.1 hba.2 (hdom a v).1
    have h' := mul_le_mul_of_nonneg_left (add_le_add_right (hdom a v).2 1)
      (mul_nonneg hL hK)
    calc
      _ ≤ (L*(1+T a v))*K := h
      _ = (L*K)*(1+T a v) := by ring
      _ ≤ _ := h'
  · exact hi.const_mul _
  · filter_upwards [hlim] with v hv
    have hm : Tendsto (fun a => ‖I a (T a v)-I a (Tinf v)‖)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),hs,hb] with a ha hsa hba
        exact hvary (show 0 < a from ha) hsa hba.1 hba.2 (hsinf v) (hdom a v).1
      · simpa only [sub_self,abs_zero,mul_zero] using
          (tendsto_const_nhds (x := L*K)).mul ((hv.sub (tendsto_const_nhds (x := Tinf v))).abs)
    have he := (tendsto_zero_iff_norm_tendsto_zero).2 hm
    have he' : Tendsto (fun a => I a (Tinf v)) (𝓝[>] (0:ℝ)) _ := hf (Tinf v) (hsinf v)
    simpa only [sub_add_cancel, zero_add] using he.add he'

end RareScaleContinuation


namespace RareScaleContinuation

open RareBlockCharacteristic
variable {J Ω Γ : Type*} [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Γ]

-- Bounded budget for the concrete logarithmic characteristic test.
set_option maxHeartbeats 500000 in
theorem critical_test_moving_continuation
    {C K H : ℝ} (hK : 0 ≤ K)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Γ)
    (Z : Ω → ℝ) (mz : Measurable Z) (hz : ∀ᵐ w ∂μ, 0 ≤ Z w)
    (ht : Tendsto (fun x : ℝ => x^(2:ℝ) * (μ {w | x < Z w}).toReal) atTop (𝓝 C))
    (hB : ∀ x > 0, (μ {w | x < Z w}).toReal ≤ K*x^(-(2:ℝ)))
    (u h : J → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H)
    (T : ℝ → Γ → ℝ) (Tinf : Γ → ℝ) (mT : ∀ a, Measurable (T a))
    (hi : Integrable (fun w => 1+Tinf w) ν)
    (hdom : ∀ a w, 0 ≤ T a w ∧ T a w ≤ Tinf w)
    (hlim : ∀ᵐ w ∂ν, Tendsto (fun a => T a w) (𝓝[>] (0:ℝ)) (𝓝 (Tinf w))) :
    Tendsto (fun a : ℝ => ∫ v, (RareCriticalInnovation.ρ a)⁻¹ • (∫ w,
      (test u h ((1+T a v)*(a*Z w))-test u h (T a v*(a*Z w))) ∂μ) ∂ν)
      (𝓝[>] (0:ℝ))
      (𝓝 (∫ v, (C*(1+2*Tinf v)) • test₂ u h 0 ∂ν)) := by
  obtain ⟨M,hM,hRange⟩ := valid_halfline u h hH hh
  have ha : -1/(2*(1+H)) ≤ (0:ℝ) := by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have hD (x : ℝ) (hx : 0 ≤ x) := hRange x (ha.trans hx)
  have h₀ := gaussian_coefficient u h
  let g := test u h
  let g' := test₁ u h
  let g'' := test₂ u h
  let F (t x : ℝ) := g ((1+t)*x)-g (t*x)
  have mg : Measurable g := by
    change Measurable (test u h)
    have mp : Measurable (phase u h) := by
      unfold phase
      exact Finset.measurable_sum _ fun j _ => (Real.measurable_log.comp
        ((measurable_const.mul measurable_id).const_add 1)).const_mul (u j)
    have mo : Measurable (osc u h) := by unfold osc; fun_prop
    unfold test
    fun_prop
  have mF : Measurable (Function.uncurry F) := by
    change Measurable (fun p : ℝ × ℝ => g ((1+p.1)*p.2)-g (p.1*p.2))
    fun_prop
  have hgd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt g (g' x) x := (hD x hx).1
  have hg'd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt g' (g'' x) x := (hD x hx).2.1
  have hb (x : ℝ) (hx : 0 ≤ x) : ‖g' x‖ ≤ M := (hD x hx).2.2.2.1
  have hb' (x : ℝ) (hx : 0 ≤ x) : ‖g'' x‖ ≤ M := (hD x hx).2.2.2.2.1
  let m (t : ℝ) : ℂ := (C*(1+2*t)) • test₂ u h 0
  refine moving_scaled (L := 2*M) (K := 1+|2*C|+5*K) (by positivity) (by positivity)
    (fun a => (RareCriticalInnovation.ρ a)⁻¹) ?_ μ ν Z mz hz F mF ?_ ?_ ?_ m ?_ T Tinf mT hi hdom hlim
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with a ha ha1
    have ha0 : 0<a := ha
    have ha' : a<1 := ha1
    have hl := Real.log_pos ((one_lt_inv₀ ha0).2 ha')
    dsimp [RareCriticalInnovation.ρ]
    positivity
  · intro x hx
    have he := RareBlockCentered.centered_block_bound (a := 0) (b := 0) (T := 0)
      le_rfl hx (le_refl (0:ℝ)) hM hgd hg'd hb hb'
    simpa [F,RareBlockCentered.D,show g' 0 = 0 from h₀.2.1,mul_assoc] using he
  · intro S hS T hT x hx
    have he := RareContinuationLipschitz.scaled_continuation_lipschitz hM hx hS hT
      hgd hg'd hb hb'
    simpa only [F,mul_assoc] using he
  · exact RareCriticalInnovation.critical_uniform_cap μ Z mz hz hK ht hB
  · intro t h0
    exact RareCriticalInnovation.critical_test_fixed_continuation μ Z mz hz hK h0 hH ht hB u h hh

end RareScaleContinuation

end
