module

public import RareMovingContinuation

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace RareDeletionError

theorem weighted_small {α Γ : Type*} [MeasurableSpace Γ] (ν : Measure Γ)
    (l : Filter α) (G : Γ → ℝ) (hI : Integrable G ν) (hG : ∀ v, 0 ≤ G v)
    (f : α → Γ → ℝ) (hIm : ∀ a, Integrable (f a) ν)
    (hf : ∀ a v, 0 ≤ f a v ∧ f a v ≤ 1)
    (hlim : Tendsto (fun a => ∫ v, f a v ∂ν) l (𝓝 0)) :
    Tendsto (fun a => ∫ v, f a v*G v ∂ν) l (𝓝 0) := by
  have hmin : Tendsto (fun B : ℝ => ∫ v, G v-min (G v) B ∂ν) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (fun v => G v)
      (μ := ν) (F := fun B : ℝ => fun v => G v-min (G v) B)
      (f := fun _ => 0) (l := atTop)
      (Eventually.of_forall fun _ => hI.aestronglyMeasurable.sub
        ((hI.aemeasurable.min aemeasurable_const).aestronglyMeasurable))
      (by filter_upwards [eventually_ge_atTop (0:ℝ)] with B hB
          apply ae_of_all
          intro v
          have hp := sub_nonneg.mpr (min_le_left (G v) B)
          rw [Real.norm_of_nonneg hp]
          exact sub_le_self _ (le_min (hG v) hB))
      hI (ae_of_all _ fun v => tendsto_const_nhds.congr'
        ((eventually_ge_atTop (G v)).mono fun B hB => by change 0 = G v-min (G v) B; rw [min_eq_left hB,sub_self]))
    simpa only [integral_zero] using h
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hehalf : 0 < ε/2 := by linarith
  obtain ⟨B,hB0,hBε⟩ :
      ∃ B : ℝ, 0 ≤ B ∧ dist (∫ v, G v-min (G v) B ∂ν) 0 < ε/2 := by
    have hh := (Metric.tendsto_nhds.1 hmin (ε/2) hehalf).and
      (eventually_ge_atTop (0:ℝ))
    obtain ⟨B,hBε,hB0⟩ := hh.exists
    exact ⟨B,hB0,hBε⟩
  have htB : Tendsto (fun a => B * ∫ v, f a v ∂ν) l (𝓝 0) := by
    simpa using hlim.const_mul B
  filter_upwards [Metric.tendsto_nhds.1 htB (ε/2) hehalf] with a ha
  have hi' : Integrable (fun v => f a v * G v) ν := by
    apply hI.mono' ((hIm a).aestronglyMeasurable.mul hI.aestronglyMeasurable)
    apply ae_of_all
    intro v
    change ‖f a v * G v‖ ≤ G v
    rw [Real.norm_of_nonneg (mul_nonneg (hf a v).1 (hG v))]
    exact mul_le_of_le_one_left (hG v) (hf a v).2
  have hiDiff : Integrable (fun v => G v-min (G v) B) ν := by
    refine hI.mono' (hI.aestronglyMeasurable.sub
      ((hI.aemeasurable.min aemeasurable_const).aestronglyMeasurable)) (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (min_le_left ..))]
    exact sub_le_self _ (le_min (hG v) hB0)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun v => mul_nonneg (hf a v).1 (hG v))]
  calc
    _ ≤ ∫ v, B*f a v+(G v-min (G v) B) ∂ν := by
      apply integral_mono hi' (((hIm a).const_mul B).add hiDiff)
      intro v
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (G v) B) (hf a v).1
      have h2 := mul_le_of_le_one_left
        (sub_nonneg.mpr (min_le_left (G v) B)) (hf a v).2
      change f a v*G v ≤ B*f a v+(G v-min (G v) B)
      linarith
    _ = B*(∫ v, f a v ∂ν)+(∫ v, G v-min (G v) B ∂ν) := by
      rw [integral_add ((hIm a).const_mul B) hiDiff,integral_const_mul]
    _ < ε := by
      rw [Real.dist_eq,sub_zero] at ha hBε
      linarith [le_abs_self (B * ∫ v, f a v ∂ν),le_abs_self (∫ v, G v-min (G v) B ∂ν)]

end RareDeletionError


namespace RareDeletionError
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

theorem normalized_product_error (μ : Measure Ω) (ν : Measure Γ) {k K : ℝ} (_hK : 0 ≤ K)
    (G : Γ → ℝ) (hI : Integrable G ν) (hG : ∀ v, 0 ≤ G v)
    (f : ℝ → Γ → ℝ) (hIm : ∀ a, Integrable (f a) ν)
    (hf : ∀ a v, 0 ≤ f a v ∧ f a v ≤ 1)
    (hlim : Tendsto (fun a => ∫ v, f a v ∂ν) (𝓝[>] (0:ℝ)) (𝓝 0))
    (P : ℝ → Ω → ℝ)
    (hP : ∀ a > 0, Integrable (P a) μ ∧ a^(-k)*(∫ w, P a w ∂μ) ≤ K)
    (E : ℝ → Γ → Ω → ℂ)
    (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ v, ∀ᵐ w ∂μ, ‖E a v w‖ ≤ (f a v*G v)*P a w) :
    Tendsto (fun a : ℝ => ∫ v, a^(-k) • (∫ w, E a v w ∂μ) ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hz := weighted_small ν (𝓝[>] (0:ℝ)) G hI hG f hIm hf hlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun a => K*(∫ v, f a v*G v ∂ν)) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [hE,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a hb ha
    have ha0 : 0 < a := ha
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
        rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg ha0.le _)]
        have hfg : 0 ≤ f a v*G v := mul_nonneg (hf a v).1 (hG v)
        calc
          _ ≤ a^(-k)*(∫ w, (f a v*G v)*P a w ∂μ) :=
            mul_le_mul_of_nonneg_left
              (norm_integral_le_of_norm_le ((hP a ha0).1.const_mul _) (hb v))
              (Real.rpow_nonneg ha0.le _)
          _ = (a^(-k)*(∫ w, P a w ∂μ))*(f a v*G v) := by rw [integral_const_mul]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hP a ha0).2 hfg
      _ = K*(∫ v, f a v*G v ∂ν) := by rw [integral_const_mul]
  · simpa only [mul_zero] using hz.const_mul K

end RareDeletionError



namespace RareDeletionError
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

theorem centered_shift_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Γ) [IsProbabilityMeasure ν]
    (Z : Ω → ℝ) (mZ : Measurable Z) (hZ : ∀ᵐ w ∂μ, 0 ≤ Z w)
    {k K C aFloor : ℝ} (hk1 : 1<k) (hk2 : k<2) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hB : ∀ x > 0, (μ {w | x < Z w}).toReal ≤ K*x^(-k))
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
    Tendsto (fun a : ℝ => ∫ v, a^(-k) • (∫ w,
      (RareBlockCentered.D g g₁ (b a v) (a*Z w) (T a v) -
       RareBlockCentered.D g g₁ 0 (a*Z w) (T a v)) ∂μ) ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine normalized_product_error (k := k) (K := K*(2/(2-k)+k/(k-1))) μ ν (by positivity)
    (fun v => 4*C*(1+G v)) hIG (fun v => mul_nonneg (by positivity) (add_nonneg zero_le_one (hG v)))
    (fun a v => min 1 |b a v|) ?_ (fun a v => ⟨le_min zero_le_one (abs_nonneg _),min_le_left ..⟩)
    hsmall (fun a w => (a*Z w)*min 1 (a*Z w))
    (fun a ha => RareHeavyCap.cap_bound μ Z mZ hZ hk1 hk2 hK ha hB)
    _ ?_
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

end RareDeletionError



namespace RareDeletionError
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

theorem normalized_unit_product_error
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Γ) [IsProbabilityMeasure ν]
    {k C : ℝ} (hk : k<2)
    (Z : Ω → ℝ) (hZ : ∀ᵐ w ∂μ, 0≤Z w) (hIZ : Integrable Z μ)
    (G : Γ → ℝ) (hIG : Integrable (fun v => 1+G v) ν)
    (E : ℝ → Γ → Ω → ℂ)
    (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ v, ∀ᵐ w ∂μ,
      ‖E a v w‖ ≤ C*a^2*(1+(1+G v)*Z w)) :
    Tendsto (fun a : ℝ => ∫ v, a^(-k) • (∫ w, E a v w ∂μ) ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let M := ∫ w, Z w ∂μ
  have hM : 0≤M := integral_nonneg_of_ae hZ
  let U (v : Γ) := 1+(1+G v)*M
  have hiU : Integrable U ν := (integrable_const (1:ℝ)).add (hIG.mul_const M)
  have hu : ∀ a > 0, a^(-k)*(C*a^2)=C*a^(2-k) := by
    intro a ha
    rw [←Real.rpow_two a, mul_left_comm, ←Real.rpow_add ha,show -k+2 = 2-k by ring]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun a => C*a^(2-k)*∫ v, U v ∂ν)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [hE,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a he ha
    have ha0 : 0<a := ha
    calc
      _ ≤ ∫ v, (C*a^(2-k))*U v ∂ν := by
        apply norm_integral_le_of_norm_le (hiU.const_mul _)
        apply ae_of_all
        intro v
        have hIZ' : Integrable (fun w => 1+(1+G v)*Z w) μ :=
          (integrable_const (1:ℝ)).add (hIZ.const_mul _)
        rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg ha0.le _)]
        calc
          _ ≤ a^(-k)*(∫ w, C*a^2*(1+(1+G v)*Z w) ∂μ) :=
            mul_le_mul_of_nonneg_left
              (norm_integral_le_of_norm_le (hIZ'.const_mul _) (he v))
              (Real.rpow_nonneg ha0.le _)
          _ = C*a^(2-k)*U v := by
            rw [integral_const_mul,←mul_assoc,hu a ha0,
              integral_add (integrable_const (1:ℝ)) (hIZ.const_mul _),integral_const,
              integral_const_mul]
            simp [U,M]
    _ = _ := by rw [integral_const_mul]
  · have hh := ((continuousAt_id (x := (0:ℝ))).rpow_const (Or.inr (show 0 ≤ 2-k by linarith))).tendsto
    have hh' := hh.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa [Real.zero_rpow (show 2-k≠0 by linarith)] using
      (hh'.const_mul C).mul_const (∫ v, U v ∂ν)

end RareDeletionError

end
