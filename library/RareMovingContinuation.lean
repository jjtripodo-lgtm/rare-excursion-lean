module

public import RareHeavyFixedBlock
public import RareHeavyCap
public import RareContinuationLipschitz

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace RareMovingContinuation

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

/-- Use the actual innovation test with an independent continuation evaluated by
the iterated integral; the second expectation has no independence among its constituent multipliers. -/
theorem moving {k K L : ℝ} (hL : 0 ≤ L)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Γ)
    (Z : Ω → ℝ) (mz : Measurable Z) (hz : ∀ᵐ w ∂μ, 0 ≤ Z w)
    (F : ℝ → ℝ → ℂ) (mF : Measurable (Function.uncurry F))
    (F0 : ∀ x ≥ 0, ‖F 0 x‖ ≤ L*(x*min 1 x))
    (hLip : ∀ S ≥ 0, ∀ T ≥ 0, ∀ x ≥ 0,
       ‖F T x - F S x‖ ≤ L*(x*min 1 x)*|T-S|)
    (hb : ∀ a > 0, Integrable (fun w => (a*Z w)*min 1 (a*Z w)) μ ∧
       a^(-k)*(∫ w, (a*Z w)*min 1 (a*Z w) ∂μ) ≤ K)
    (m : ℂ) (hf : ∀ t ≥ 0, Tendsto
       (fun a : ℝ => a^(-k) • ∫ w, F t (a*Z w) ∂μ)
       (𝓝[>] (0:ℝ)) (𝓝 (((1+t)^k-t^k) • m)))
    (T : ℝ → Γ → ℝ) (Tinf : Γ → ℝ) (mT : ∀ a, Measurable (T a))
    (hi : Integrable (fun w => 1+Tinf w) ν)
    (hdom : ∀ a w, 0 ≤ T a w ∧ T a w ≤ Tinf w)
    (hlim : ∀ᵐ w ∂ν, Tendsto (fun a => T a w) (𝓝[>] (0:ℝ)) (𝓝 (Tinf w))) :
    Tendsto (fun a : ℝ => ∫ v, a^(-k) • (∫ w, F (T a v) (a*Z w) ∂μ) ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ v, ((1+Tinf v)^k-(Tinf v)^k) • m ∂ν)) := by
  let I (a t : ℝ) := a^(-k) • ∫ w, F t (a*Z w) ∂μ
  let P (a : ℝ) (w : Ω) := (a*Z w)*min 1 (a*Z w)
  have hK : 0 ≤ K := by
    have hi := (hb 1 zero_lt_one).2
    exact le_trans (mul_nonneg (Real.rpow_nonneg zero_le_one _)
       (integral_nonneg_of_ae (hz.mono fun _ hw => by positivity))) hi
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
  have intF {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
      Integrable (fun w => F t (a*Z w)) μ :=
    ((hb a ha).1.const_mul (L*(1+t))).mono' (mi a t).aestronglyMeasurable
      (hz.mono fun _ hw => hnorm ht (mul_nonneg ha.le hw))
  have hbI {a t : ℝ} (ha : 0<a) (ht : 0≤t) : ‖I a t‖ ≤ (L*(1+t))*K := by
    dsimp only [I]
    rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg ha.le _)]
    calc
      _ ≤ a^(-k) * ∫ w, (L*(1+t))*P a w ∂μ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
          ((hb a ha).1.const_mul _) (hz.mono fun _ hw => hnorm ht (mul_nonneg ha.le hw)))
          (Real.rpow_nonneg ha.le _)
      _ = (L*(1+t))*(a^(-k)*∫ w, P a w ∂μ) := by rw [integral_const_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb a ha).2 (by positivity)
  have hvary {a s t : ℝ} (ha : 0<a) (hs : 0≤s) (ht : 0≤t) :
      ‖I a t-I a s‖ ≤ (L*K)*|t-s| := by
    dsimp only [I]
    rw [←smul_sub,←integral_sub (intF ha ht) (intF ha hs),
      norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg ha.le _)]
    calc
      _ ≤ a^(-k) * ∫ w, (L*|t-s|)*P a w ∂μ := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ha.le _)
        apply norm_integral_le_of_norm_le ((hb a ha).1.const_mul _)
        filter_upwards [hz] with w hw
        have h := hLip s hs t ht (a*Z w) (mul_nonneg ha.le hw)
        simpa only [P,mul_right_comm L] using h
      _ = (L*|t-s|)*(a^(-k)*∫ w, P a w ∂μ) := by rw [integral_const_mul]; ring
      _ ≤ (L*|t-s|)*K := mul_le_mul_of_nonneg_left (hb a ha).2 (by positivity)
      _ = _ := by ring
  have hsinf (v : Γ) : 0≤Tinf v := (hdom 1 v).1.trans (hdom 1 v).2
  change Tendsto (fun a : ℝ => ∫ v, I a (T a v) ∂ν) _ _
  apply tendsto_integral_filter_of_dominated_convergence (fun v => (L*K)*(1+Tinf v))
  · apply Eventually.of_forall
    intro a
    have hprod : Measurable (fun p : Γ × Ω => F (T a p.1) (a*Z p.2)) :=
      mF.comp (((mT a).comp measurable_fst).prodMk (measurable_const.mul (mz.comp measurable_snd)))
    exact (hprod.aestronglyMeasurable.integral_prod_right' (μ := ν) (ν := μ)).const_smul (a^(-k) : ℝ)
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a ha
    apply ae_of_all
    intro v
    have h := hbI (show 0 < a from ha) (hdom a v).1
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
      · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a ha
        exact hvary (show 0 < a from ha) (hsinf v) (hdom a v).1
      · simpa only [sub_self,abs_zero,mul_zero] using
          (tendsto_const_nhds (x := L*K)).mul ((hv.sub (tendsto_const_nhds (x := Tinf v))).abs)
    have he := (tendsto_zero_iff_norm_tendsto_zero).2 hm
    have he' : Tendsto (fun a => I a (Tinf v)) (𝓝[>] (0:ℝ)) _ := hf (Tinf v) (hsinf v)
    simpa only [sub_add_cancel, zero_add] using he.add he'

end RareMovingContinuation


namespace RareMovingContinuation

open RareBlockCharacteristic
variable {J Ω Γ : Type*} [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Γ]

-- Bounded budget for the concrete logarithmic characteristic test.
set_option maxHeartbeats 500000 in
theorem actual_test_moving_continuation
    {k C K H : ℝ} (hk1 : 1 < k) (hk2 : k < 2) (hK : 0 ≤ K)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Γ)
    (Z : Ω → ℝ) (mz : Measurable Z) (hz : ∀ᵐ w ∂μ, 0 ≤ Z w)
    (ht : Tendsto (fun x : ℝ => x^k * (μ {w | x < Z w}).toReal) atTop (𝓝 C))
    (hB : ∀ x > 0, (μ {w | x < Z w}).toReal ≤ K*x^(-k))
    (u h : J → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H)
    (T : ℝ → Γ → ℝ) (Tinf : Γ → ℝ) (mT : ∀ a, Measurable (T a))
    (hi : Integrable (fun w => 1+Tinf w) ν)
    (hdom : ∀ a w, 0 ≤ T a w ∧ T a w ≤ Tinf w)
    (hlim : ∀ᵐ w ∂ν, Tendsto (fun a => T a w) (𝓝[>] (0:ℝ)) (𝓝 (Tinf w))) :
    Tendsto (fun a : ℝ => ∫ v, a^(-k) • (∫ w,
      (test u h ((1+T a v)*(a*Z w))-test u h (T a v*(a*Z w))) ∂μ) ∂ν)
      (𝓝[>] (0:ℝ))
      (𝓝 (∫ v, ((1+Tinf v)^k-(Tinf v)^k) •
        ((C*k) • (∫ x in Ioi (0:ℝ), x^(-1-k) • test u h x)) ∂ν)) := by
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
  let m : ℂ := (C*k) • ∫ x in Ioi (0:ℝ), x^(-1-k) • g x
  refine moving (L := 2*M) (K := K*(2/(2-k)+k/(k-1))) (by positivity)
    μ ν Z mz hz F mF ?_ ?_ ?_ m ?_ T Tinf mT hi hdom hlim
  · intro x hx
    have he := RareBlockCentered.centered_block_bound (a := 0) (b := 0) (T := 0)
      le_rfl hx (le_refl (0:ℝ)) hM hgd hg'd hb hb'
    simpa [F,RareBlockCentered.D,show g' 0 = 0 from h₀.2.1,mul_assoc] using he
  · intro S hS T hT x hx
    have he := RareContinuationLipschitz.scaled_continuation_lipschitz hM hx hS hT
      hgd hg'd hb hb'
    simpa only [F,mul_assoc] using he
  · exact fun a ha => RareHeavyCap.cap_bound μ Z mz hz hk1 hk2 hK ha hB
  · intro t h0
    have ht' := RareHeavyFixedBlock.actual_test_fixed_continuation μ Z mz hz
      hk1 hk2 hK h0 ht hB u h hH hh
    simpa only [F,m,smul_smul,mul_comm (C*k)] using ht'

end RareMovingContinuation

end
