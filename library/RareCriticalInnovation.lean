module

public import RareHeavyActualEarly
public import ExcursionCappedMoment
public import ExcursionTruncation

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace RareCriticalInnovation
variable {Ω : Type*} [MeasurableSpace Ω]

def ρ (a : ℝ) := a^2*Real.log a⁻¹

theorem tail_cap {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hZ : Measurable Z) (hZ0 : ∀ᵐ w ∂μ, 0≤Z w)
    {K a : ℝ} (hK : 0≤K) (ha : 0<a)
    (hB : ∀ x>0, (μ {w | x<Z w}).toReal ≤ K*x^(-(2:ℝ))) :
    Integrable (fun w => if a*Z w≤1 then (a*Z w)^3 else a*Z w) μ ∧
      (∫ w, (if a*Z w≤1 then (a*Z w)^3 else a*Z w) ∂μ) ≤ 5*K*a^2 := by
  let U := fun w => a*Z w
  have mU : Measurable U := hZ.const_mul a
  have nU : ∀ᵐ w ∂μ, 0≤U w := hZ0.mono fun _ hw => mul_nonneg ha.le hw
  have ht (x : ℝ) (hx : 0<x) : μ {w | x<U w} ≤ ENNReal.ofReal ((K*a^2)*x^(-(2:ℝ))) := by
    have hscale := RareVectorTailTest.affine_scaled_tail_cap μ Z hB ha hx
    have hh := mul_le_mul_of_nonneg_left hscale (Real.rpow_nonneg ha.le (2:ℝ))
    rw [←mul_assoc,←Real.rpow_add ha,add_neg_cancel,Real.rpow_zero,one_mul] at hh
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_le_ofReal_iff (by positivity)]
    simpa [mul_left_comm,mul_assoc,Real.rpow_two,U] using hh
  obtain ⟨⟨hL,hLb⟩,⟨hH,hHb⟩⟩ := ExcursionTruncation.two_sided μ U mU
    (show (0:ℝ)<1 by norm_num) (show (1:ℝ)<2 by norm_num) (show (2:ℝ)<3 by norm_num)
    (mul_nonneg hK (sq_nonneg a)) zero_lt_one zero_lt_one nU ht
  have he : (fun w => if U w≤1 then (U w)^3 else U w) =
      (fun w => if U w ≤ 1 then U w^(3:ℝ) else 0) +
      (fun w => if 1<U w then U w^(1:ℝ) else 0) := by
    funext w
    rcases le_or_gt (U w) 1 with hw | hw
    · simp [hw,not_lt_of_ge hw ]
    · simp [hw,hw.not_ge]
  change Integrable (fun w => if U w≤1 then (U w)^3 else U w) μ ∧
    (∫ w, (if U w≤1 then (U w)^3 else U w) ∂μ) ≤ _
  rw [he]
  refine ⟨hL.add hH,?_⟩
  rw [integral_add' hL hH]
  have h := add_le_add hLb hHb
  norm_num at h
  linarith

/-- Critical logarithmic expectation limit for any complex test with a
quadratic germ and at most linear error growth above the unit cutoff. -/
theorem capped_quadratic
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (mZ : Measurable Z) (hZ : ∀ᵐ w ∂μ, 0≤Z w)
    {C K D : ℝ} (hK : 0≤K) (hD : 0≤D)
    (ht : Tendsto (fun x : ℝ => x^(2:ℝ)*(μ {w | x<Z w}).toReal) atTop (𝓝 C))
    (hB : ∀ x>0, (μ {w | x<Z w}).toReal≤K*x^(-(2:ℝ)))
    (F : ℝ → ℂ) (mF : Measurable F) (v : ℂ)
    (hF : ∀ x≥0, ‖F x-min (x^2) 1 • v‖ ≤ D*(if x≤1 then x^3 else x)) :
    Tendsto (fun a : ℝ => (ρ a)⁻¹ • (∫ w, F (a*Z w) ∂μ))
      (𝓝[>] (0:ℝ)) (𝓝 ((2*C) • v)) := by
  let P (a : ℝ) (w : Ω) : ℝ := min ((a*Z w)^2) 1
  let E (a : ℝ) (w : Ω) := F (a*Z w)-P a w • v
  have hCapLim := ExcursionCappedMoment.cap_power_small_t μ Z mZ hZ
    (show (0:ℝ)<2 by norm_num) ht
  have hP : Tendsto (fun a : ℝ => (ρ a)⁻¹*(∫ w, P a w ∂μ)) (𝓝[>] (0:ℝ)) (𝓝 (2*C)) := by
    simpa only [ρ,P,Real.rpow_two,div_eq_mul_inv,mul_comm] using hCapLim
  have hPlim : Tendsto (fun a : ℝ => (ρ a)⁻¹ • (∫ w, P a w • v ∂μ))
      (𝓝[>] (0:ℝ)) (𝓝 ((2*C) • v)) := by
    simpa only [integral_smul_const, smul_smul] using hP.smul_const v
  have hE : Tendsto (fun a : ℝ => (ρ a)⁻¹ • (∫ w, E a w ∂μ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun a => (5*K*D)*(Real.log a⁻¹)⁻¹)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with a ha ha1
      have ha0 : 0<a := ha
      have ha' : a<1 := ha1
      have hl : 0 < Real.log a⁻¹ := Real.log_pos ((one_lt_inv₀ ha0).2 ha')
      have hρ : 0 < ρ a := by dsimp [ρ]; positivity
      obtain ⟨hi,hb⟩ := tail_cap Z mZ hZ hK ha0 hB
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
      calc
        _ ≤ (ρ a)⁻¹*(∫ w, D*(if a*Z w≤1 then (a*Z w)^3 else a*Z w) ∂μ) :=
          mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (hi.const_mul D)
            (hZ.mono fun w hw => hF _ (mul_nonneg ha0.le hw))) (inv_nonneg.mpr hρ.le)
        _ ≤ (ρ a)⁻¹*(D*(5*K*a^2)) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hD) (inv_nonneg.mpr hρ.le)
        _ = _ := by
          dsimp only [ρ]
          field_simp [(pow_ne_zero 2 ha0.ne'),hl.ne']
    · have hlog := RareBlockBudgets.log_tends
      have ht := tendsto_inv_atTop_zero.comp hlog
      simpa [RareBlockBudgets.ℓ] using ht.const_mul (5*K*D)
  have h := hE.add hPlim
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a ha
  have ha0 : 0<a := ha
  have hPI : Integrable (P a) μ :=
    (integrable_const (1:ℝ)).mono' ((mZ.const_mul a).pow_const 2 |>.min measurable_const).aestronglyMeasurable
      (ae_of_all _ fun w => by
        change ‖min ((a*Z w)^2) 1‖≤1
        rw [Real.norm_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
        exact min_le_right ..)
  have hPv : Integrable (fun w => P a w • v) μ := hPI.smul_const v
  obtain ⟨hI,_⟩ := tail_cap Z mZ hZ hK ha0 hB
  have hIE : Integrable (E a) μ := by
    refine (hI.const_mul D).mono' ?_ (hZ.mono fun w hw => hF _ (mul_nonneg ha0.le hw))
    exact (((mF.comp (mZ.const_mul a)).aestronglyMeasurable).sub hPv.aestronglyMeasurable)
  rw [← smul_add,←integral_add hIE hPv]
  apply congrArg (fun z : ℂ => (ρ a)⁻¹ • z)
  exact integral_congr_ae (ae_of_all _ fun w => sub_add_cancel _ _)

end RareCriticalInnovation


namespace RareCriticalInnovation
open RareBlockCharacteristic
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

private theorem bound_segment {f d : ℝ → ℂ} {x C : ℝ} (hx : 0≤x)
    (hd : ∀ y ∈ Icc 0 x, HasDerivAt f (d y) y) (hb : ∀ y ∈ Icc 0 x, ‖d y‖≤C) :
    ‖f x - f 0‖≤C*x := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 x)
    (f := f) (f' := d) (fun y hy => (hd y hy).hasDerivWithinAt) hb
    (convex_Icc _ _) (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx)
  simpa only [sub_zero,Real.norm_of_nonneg hx] using hh

theorem quadratic_error {g g₁ g₂ g₃ : ℝ → ℂ} {C x : ℝ}
    (hx : 0≤x) (hC : 0≤C) (h0 : g 0=0) (h1 : g₁ 0=0)
    (hd₀ : ∀ x≥0, HasDerivAt g (g₁ x) x)
    (hd₁ : ∀ x≥0, HasDerivAt g₁ (g₂ x) x)
    (hd₂ : ∀ x≥0, HasDerivAt g₂ (g₃ x) x)
    (hb : ∀ x≥0, ‖g₃ x‖≤C) :
    ‖g x-(x^2/2) • g₂ 0‖≤C*x^3 := by
  let f (y : ℝ) := g y-(y^2/2) • g₂ 0
  let d (y : ℝ) := g₁ y-y • g₂ 0
  have hfd (y : ℝ) (hy : 0≤y) : HasDerivAt f (d y) y := by
    have h := (((hasDerivAt_id' y).pow 2).div_const 2).smul_const (g₂ 0)
    change HasDerivAt (g - fun t : ℝ => (t^2/2) • g₂ 0) (d y) y
    simpa only [d,id_eq,Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat,mul_one,pow_one,
      show (2:ℝ)*y/2=y by ring] using ((hd₀ y hy).sub h)
  have hdd (y : ℝ) (hy : 0≤y) : HasDerivAt d (g₂ y-g₂ 0) y := by
    change HasDerivAt (g₁ - fun t : ℝ => t • g₂ 0) (g₂ y-g₂ 0) y
    simpa only [one_smul] using ((hd₁ y hy).sub ((hasDerivAt_id' y).smul_const (g₂ 0)))
  have hdB (y : ℝ) (hy : y∈Icc (0:ℝ) x) : ‖d y‖≤C*x^2 := by
    have h := bound_segment hy.1 (fun z hz => hdd z hz.1) (fun z hz => by
      calc
        _ ≤ C*z := bound_segment hz.1 (fun w hw => hd₂ w hw.1) (fun w hw => hb w hw.1)
        _ ≤ C*x := mul_le_mul_of_nonneg_left (hz.2.trans hy.2) hC)
    have hh : d 0 = 0 := by simp [d,h1]
    rw [hh,sub_zero] at h
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hC hx)])
  have hf0 : f 0=0 := by simp [f,h0]
  have h := bound_segment hx (fun y hy => hfd y hy.1) hdB
  rw [hf0,sub_zero] at h
  exact h.trans_eq (by ring)

-- Bounded budget for the concrete Gaussian test and coefficient.
set_option maxHeartbeats 600000 in
theorem critical_test_fixed_continuation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (mZ : Measurable Z) (hZ : ∀ᵐ w ∂μ, 0≤Z w)
    {C K T H : ℝ} (hK : 0≤K) (hT : 0≤T) (hH : 0≤H)
    (ht : Tendsto (fun x : ℝ => x^(2:ℝ)*(μ {w | x<Z w}).toReal) atTop (𝓝 C))
    (hB : ∀ x>0, (μ {w | x<Z w}).toReal≤K*x^(-(2:ℝ)))
    (u h : J → ℝ) (hh : ∀ j, 0≤h j ∧ h j≤H) :
    Tendsto (fun a : ℝ => (ρ a)⁻¹ • (∫ w,
      (test u h ((1+T)*(a*Z w))-test u h (T*(a*Z w))) ∂μ))
      (𝓝[>] (0:ℝ)) (𝓝 ((C*(1+2*T)) • test₂ u h 0)) := by
  obtain ⟨M,hM,hRange⟩ := valid_halfline u h hH hh
  have ha : -1/(2*(1+H))≤(0:ℝ) :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have hD (x : ℝ) (hx : 0≤x) := hRange x (ha.trans hx)
  have h₀ := gaussian_coefficient u h
  let g := test u h
  let g₁ := test₁ u h
  let g₂ := test₂ u h
  let F (x : ℝ) := g ((1+T)*x)-g (T*x)
  let v : ℂ := ((1+2*T)/2) • g₂ 0
  have mg : Measurable g := by
    change Measurable (test u h)
    have mp : Measurable (phase u h) := by
      unfold phase
      exact Finset.measurable_sum _ fun j _ => (Real.measurable_log.comp
        ((measurable_const.mul measurable_id).const_add 1)).const_mul (u j)
    have mo : Measurable (osc u h) := by unfold osc; fun_prop
    unfold test
    fun_prop
  have mF : Measurable F := (mg.comp (measurable_id.const_mul _)).sub
    (mg.comp (measurable_id.const_mul _))
  let D := M*((1+T)^3+T^3)+M+‖v‖
  have hD0 : 0≤D := by dsimp only [D]; positivity
  have hApprox (x : ℝ) (hx : 0≤x) :
      ‖F x-min (x^2) 1 • v‖≤D*(if x≤1 then x^3 else x) := by
    have he₀ (y : ℝ) (hy : 0≤y) :=
      quadratic_error hy hM h₀.1 h₀.2.1 (fun w hw => (hD w hw).1)
        (fun w hw => (hD w hw).2.1) (fun w hw => (hD w hw).2.2.1)
        (fun w hw => (hD w hw).2.2.2.2.2)
    rcases le_or_gt x 1 with h1 | h1
    · rw [min_eq_left (by nlinarith [sq_nonneg x] : x^2≤1),ite_eq_left h1]
      have hpos : 0≤(1+T)*x := by positivity
      have htpos : 0≤T*x := mul_nonneg hT hx
      have hQ : F x-x^2 • v =
          (g ((1+T)*x)-((((1+T)*x)^2/2) • g₂ 0)) -
          (g (T*x)-(((T*x)^2/2) • g₂ 0)) := by
        dsimp only [F,v]
        rw [smul_smul]
        have he : x^2*((1+2*T)/2) = (((1+T)*x)^2/2)-((T*x)^2/2) := by ring
        rw [he,sub_smul]
        abel
      rw [hQ]
      calc
        _ ≤ ‖g ((1+T)*x)-((((1+T)*x)^2/2) • g₂ 0)‖ +
              ‖g (T*x)-(((T*x)^2/2) • g₂ 0)‖ := norm_sub_le _ _
        _ ≤ M*((1+T)*x)^3+M*(T*x)^3 := add_le_add (he₀ _ hpos) (he₀ _ htpos)
        _ = (M*((1+T)^3+T^3))*x^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith [norm_nonneg v]) (by positivity)
    · rw [min_eq_right (by nlinarith : 1≤x^2),one_smul,ite_eq_right h1.not_ge]
      have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Ici 0) (f := g) (f' := g₁)
        (fun y hy => ((hD y hy).1).hasDerivWithinAt)
        (fun y hy => (hD y hy).2.2.2.1) (convex_Ici 0)
        (show T*x ∈ Ici 0 from mul_nonneg hT hx)
        (show (1+T)*x ∈ Ici 0 from by show 0≤(1+T)*x; positivity)
      rw [show (1+T)*x-T*x=x by ring,Real.norm_of_nonneg hx] at hh
      have hD' : M+‖v‖≤D := by
        have hp : 0 ≤ M*((1+T)^3+T^3) := by positivity
        dsimp only [D]
        linarith
      calc
        _ ≤ ‖F x‖+‖v‖ := norm_sub_le _ _
        _ ≤ M*x + ‖v‖ := add_le_add_left hh _
        _ ≤ (M+‖v‖)*x := by nlinarith [mul_nonneg (norm_nonneg v) (show 0≤x-1 by linarith)]
        _ ≤ _ := mul_le_mul_of_nonneg_right hD' hx
  have hv := capped_quadratic μ Z mZ hZ hK hD0 ht hB F mF v hApprox
  have he : (2*C) • v = (C*(1+2*T)) • test₂ u h 0 := by
    dsimp only [v,g₂]
    rw [smul_smul]
    apply congrArg (fun r : ℝ => r • test₂ u h 0)
    ring
  rw [he] at hv
  exact hv

end RareCriticalInnovation

end
