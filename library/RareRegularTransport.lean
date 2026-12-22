module

public import RareRegularDeletion
public import RareCriticalDeletionError

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace RareRegularDeletion
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

private theorem feature_bounds {a z t G : ℝ} (ha : 0≤a) (hz : 0≤z) (ht : 0≤t) (htG : t≤G) :
    |a*(z*t+(z-1))| + |a*z*t| ≤ a*((2*G+1)*(1+z)) ∧
      |a*(z*t+(z-1))-a*z*t| ≤ a*(1+z) := by
  have hz1 : |z-1|≤1+z := by
    apply abs_le.mpr
    constructor <;> linarith
  have hzt : 0≤z*t := mul_nonneg hz ht
  constructor
  · rw [abs_mul,abs_of_nonneg ha,show a*z*t=a*(z*t) by ring,abs_mul,abs_of_nonneg ha,abs_of_nonneg hzt]
    have h : |z*t+(z-1)|≤z*t+(1+z) := (abs_add_le (z*t) (z-1)).trans (by
      rw [abs_of_nonneg hzt]
      exact add_le_add_right hz1 _)
    have hh := mul_le_mul_of_nonneg_left htG hz
    have hG := ht.trans htG
    calc
      _ ≤ a*(z*t+(1+z))+a*(z*t) := add_le_add_left (mul_le_mul_of_nonneg_left h ha) _
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_left
          (show z*t+(1+z)+z*t ≤ (2*G+1)*(1+z) by nlinarith) ha
        linarith only [H]
  · rw [show a*(z*t+(z-1))-a*z*t=a*(z-1) by ring,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left hz1 ha

theorem centered_transport
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Γ)
    (Z : Ω → ℝ) (mZ : Measurable Z) (hz : ∀ᵐ w ∂μ, 0≤Z w)
    (hIZ : Integrable (fun w => (1+Z w)^2) μ)
    (G : Γ → ℝ) (hG : ∀ v, 0≤G v) (hIG : Integrable (fun v => (2*G v+1)) ν)
    (T b : ℝ → Γ → ℝ) (mT : ∀ a, Measurable (T a)) (mb : ∀ a, Measurable (b a))
    (hT : ∀ a v, 0≤T a v ∧ T a v≤G v)
    (hTlim : ∀ᵐ v ∂ν, Tendsto (fun a => T a v) (𝓝[>] (0:ℝ)) (𝓝 (G v)))
    (hSmall : Tendsto (fun a : ℝ => ∫ v, min 1 |b a v| ∂ν) (𝓝[>] (0:ℝ)) (𝓝 0))
    [IsFiniteMeasure ν]
    {ell C : ℝ} (hell : ell<0) (hC : 0≤C)
    (hfloor : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ v, ell≤b a v-a)
    (g d e f : ℝ → ℂ) (mg : Measurable g) (md : Measurable d) (h0 : g 0=0) (h1 : d 0=0)
    (hd : ∀ x≥ell, HasDerivAt g (d x) x) (he : ∀ x≥ell, HasDerivAt d (e x) x)
    (hf : ∀ x≥ell, HasDerivAt e (f x) x)
    (hb₂ : ∀ x≥ell, ‖e x‖≤C) (hb₃ : ∀ x≥ell, ‖f x‖≤C) :
    Tendsto (fun a : ℝ => ∫ v, (a^2)⁻¹ • (∫ w, centered g d (b a v)
      (a*(Z w*T a v+(Z w-1))) (a*Z w*T a v) ∂μ) ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ v, ∫ w,
        (Z w*G v*(Z w-1)+(Z w-1)^2/2) • e 0 ∂μ ∂ν)) := by
  let s (a : ℝ) (v : Γ) (w : Ω) := a*(Z w*T a v+(Z w-1))
  let t (a : ℝ) (v : Γ) (w : Ω) := a*Z w*T a v
  let F (a : ℝ) (v : Γ) (w : Ω) := (a^2)⁻¹ • centered g d 0 (s a v w) (t a v w)
  let L (v : Γ) (w : Ω) := (Z w*G v*(Z w-1)+(Z w-1)^2/2) • e 0
  have hsmallA : ∀ᶠ a : ℝ in 𝓝[>] 0, a < -ell :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (neg_pos.mpr hell))
  have hFloor {a : ℝ} (ha : 0<a) (ha' : a < -ell) (v : Γ) :
      ∀ᵐ w ∂μ, ell ≤ s a v w ∧ ell≤t a v w := hz.mono fun w hw => by
    have ht := mul_nonneg hw (hT a v).1
    have H := mul_nonneg ha.le (add_nonneg ht hw)
    exact ⟨by dsimp only [s]; nlinarith,hell.le.trans (mul_nonneg (mul_nonneg ha.le hw) (hT a v).1)⟩
  have hEnvelope (a : ℝ) (ha : 0<a) (ha' : a< -ell) (v : Γ) :
      ∀ᵐ w ∂μ, ‖F a v w‖≤(C*(2*G v+1))*(1+Z w)^2 := by
    filter_upwards [hz,hFloor ha ha' v] with w hw hST
    have H := centered_bound hC hell.le (by simpa using hST.1) (by simpa using hST.2) hd he hb₂
    have Hb := feature_bounds ha.le hw (hT a v).1 (hT a v).2
    change ‖(a^2)⁻¹ • centered g d 0 (s a v w) (t a v w)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg a))]
    calc
      _ ≤ (a^2)⁻¹*((C*(|s a v w| +|t a v w|))*|s a v w-t a v w|) :=
        mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (sq_nonneg a))
      _ ≤ (a^2)⁻¹*((C*(a*((2*G v+1)*(1+Z w))))*(a*(1+Z w))) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg a))
        exact mul_le_mul (mul_le_mul_of_nonneg_left Hb.1 hC) Hb.2 (abs_nonneg _) (by have := hG v; positivity)
      _ = _ := by field_simp
  have mF (a : ℝ) : Measurable (fun p : Γ × Ω => F a p.1 p.2) := by
    have ms : Measurable (fun p : Γ × Ω => s a p.1 p.2) :=
      (((mZ.comp measurable_snd).mul ((mT a).comp measurable_fst)).add
        ((mZ.comp measurable_snd).sub_const 1)).const_mul _
    have mt : Measurable (fun p : Γ × Ω => t a p.1 p.2) :=
      ((mZ.comp measurable_snd).const_mul a).mul ((mT a).comp measurable_fst)
    have hh := ((mg.comp ms).sub (mg.comp mt)).const_smul ((a^2)⁻¹ : ℝ)
    have eqF : (fun p : Γ × Ω => F a p.1 p.2) =
        ((a^2)⁻¹ : ℝ) • ((g ∘ fun p : Γ × Ω => s a p.1 p.2) - g ∘ fun p => t a p.1 p.2) := by
      funext p
      change (a^2)⁻¹ • centered g d 0 (s a p.1 p.2) (t a p.1 p.2) = _
      rw [centered,zero_add,zero_add,h1,smul_zero,sub_zero]
      rfl
    rw [eqF]
    exact hh
  let I (a : ℝ) (v : Γ) := ∫ w, F a v w ∂μ
  have hInner : ∀ᵐ v ∂ν, Tendsto (fun a => I a v) (𝓝[>] (0:ℝ)) (𝓝 (∫ w, L v w ∂μ)) := by
    filter_upwards [hTlim] with v hv
    apply tendsto_integral_filter_of_dominated_convergence (fun w => (C*(2*G v+1))*(1+Z w)^2)
    · exact Eventually.of_forall fun a =>
        ((mF a).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · filter_upwards [hsmallA,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a ha' ha
      exact hEnvelope a ha ha' v
    · exact hIZ.const_mul _
    · filter_upwards [hz] with w hw
      exact regular_pointwise hC h0 h1 hell hw hd he hf hb₃ (fun a => T a v) (fun a => hT a v) hv
  have hOuter : Tendsto (fun a => ∫ v, I a v ∂ν) (𝓝[>] (0:ℝ)) (𝓝 (∫ v, ∫ w, L v w ∂μ ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun v => (C*(∫ w, (1+Z w)^2 ∂μ))*(2*G v+1))
    · exact Eventually.of_forall (fun a => ((mF a).aestronglyMeasurable.integral_prod_right' (μ := ν) (ν := μ)))
    · filter_upwards [hsmallA,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a ha' ha
      exact ae_of_all _ fun v => (norm_integral_le_of_norm_le (hIZ.const_mul _) (hEnvelope a ha ha' v)).trans_eq
        (by rw [integral_const_mul]; ring)
    · exact hIG.const_mul _
    · exact hInner
  let Err (a : ℝ) (v : Γ) (w : Ω) :=
    centered g d (b a v) (s a v w) (t a v w)-centered g d 0 (s a v w) (t a v w)
  have hErr : Tendsto (fun a : ℝ => ∫ v, (a^2)⁻¹ • (∫ w, Err a v w ∂μ) ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply RareDeletionError.normalized_product_error_scaled (K := ∫ w, (1+Z w)^2 ∂μ)
      μ ν (integral_nonneg fun _ => sq_nonneg _) (fun a => (a^2)⁻¹)
      (Eventually.of_forall fun _ => inv_nonneg.mpr (sq_nonneg _))
      (fun v => 2*C*(2*G v+1)) (hIG.const_mul _) (fun v => by have := hG v; positivity)
      (fun a v => min 1 |b a v|) ?_ (fun a v => ⟨le_min zero_le_one (abs_nonneg _),min_le_left ..⟩)
      hSmall (fun a w => (a^2)*(1+Z w)^2) ?_ Err ?_
    · intro a
      exact (integrable_const (1:ℝ)).mono' (measurable_const.min (continuous_abs.measurable.comp (mb a))).aestronglyMeasurable
        (ae_of_all _ fun _ => by rw [Real.norm_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left ..)
    · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a ha
      refine ⟨hIZ.const_mul _,?_⟩
      rw [integral_const_mul,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (show 0<a from ha).ne'),one_mul]
    · filter_upwards [hfloor,hsmallA,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a hb ha' ha
      intro v
      have ha0 : 0<a := ha
      filter_upwards [hz,hFloor ha0 ha' v] with w hw hst
      have hbt : 0≤t a v w := by dsimp [t]; have := (hT a v).1; positivity
      have hbs : -a≤s a v w := by
        have H := mul_nonneg ha0.le (add_nonneg (mul_nonneg hw (hT a v).1) hw)
        dsimp [s]; linarith
      have hb' (v : Γ) : ell≤b a v := by linarith [hb v]
      have H := shift_bound hC (hb' v) (by linarith [hb v]) (by linarith [hb' v])
        hell.le hst.1 hst.2 hd he hf hb₂ hb₃
      have Hb := feature_bounds ha0.le hw (hT a v).1 (hT a v).2
      change ‖Err a v w‖≤_
      calc
        _ ≤ (2*C*min 1 |b a v|)*(|s a v w| + |t a v w|)*|s a v w-t a v w| := H
        _ ≤ (2*C*min 1 |b a v|)*(a*((2*G v+1)*(1+Z w)))*(a*(1+Z w)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left Hb.1 (by positivity)) Hb.2
            (abs_nonneg _) (by have := hG v; positivity)
        _ = _ := by ring
  have h := hErr.add hOuter
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hfloor,hsmallA,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a hb ha' ha
  have ha0 : 0<a := ha
  have hg₁' (v : Γ) :
      Integrable (fun w => centered g d 0 (s a v w) (t a v w)) μ := by
    refine (hIZ.const_mul (a^2*(C*(2*G v+1)))).mono' ?_ ?_
    · have hh := (mF a).comp ((measurable_const : Measurable (fun _ : Ω => v)).prodMk measurable_id)
      have hhs := hh.const_smul (a^2 : ℝ)
      have heq : (fun w => (a^2) • F a v w) = fun w => centered g d 0 (s a v w) (t a v w) := by
        funext w
        dsimp only [F]
        rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ha0.ne'),one_smul]
      change Measurable (fun w => (a^2) • F a v w) at hhs
      rw [heq] at hhs
      exact hhs.aestronglyMeasurable
    · filter_upwards [hEnvelope a ha0 ha' v] with w hw
      have hh := mul_le_mul_of_nonneg_left hw (sq_nonneg a)
      dsimp only [F] at hh
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg a)),←mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ ha0.ne'),one_mul] at hh
      simpa only [mul_assoc] using hh
  have hg₃' (v : Γ) :
      Integrable (fun w => centered g d (b a v) (s a v w) (t a v w)) μ := by
    have hS : Measurable (s a v) := (((mZ.mul_const (T a v)).add (mZ.sub_const 1)).const_mul a)
    have hT' : Measurable (t a v) := ((mZ.const_mul a).mul_const (T a v))
    apply (hIZ.const_mul (a^2*(C*(2*G v+1)))).mono'
    · exact (((mg.comp (hS.const_add _)).sub (mg.comp (hT'.const_add _))).sub
        ((hS.sub hT').smul measurable_const)).aestronglyMeasurable
    · filter_upwards [hz] with w hw
      have hbt : 0≤t a v w := by dsimp [t]; have := (hT a v).1; positivity
      have hbs : -a≤s a v w := by
        have H := mul_nonneg ha0.le (add_nonneg (mul_nonneg hw (hT a v).1) hw)
        dsimp [s]; linarith
      have hb' : ell≤b a v := by linarith [hb v]
      have H := centered_bound (s := s a v w) (t := t a v w) hC hb' (by linarith [hb v]) (by linarith)
        hd he hb₂
      have Hb := feature_bounds ha0.le hw (hT a v).1 (hT a v).2
      calc
        _ ≤ (C*(|s a v w| +|t a v w|))*|s a v w-t a v w| := H
        _ ≤ (C*(a*((2*G v+1)*(1+Z w))))*(a*(1+Z w)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left Hb.1 hC) Hb.2
            (abs_nonneg _) (by have := hG v; positivity)
        _ = _ := by ring
  have hscalar (v : Γ) : (a^2)⁻¹ • (∫ w, Err a v w ∂μ) + I a v =
      (a^2)⁻¹ • (∫ w, centered g d (b a v) (s a v w) (t a v w) ∂μ) := by
    change (a^2)⁻¹ • (∫ w, Err a v w ∂μ) + (∫ w, F a v w ∂μ) = _
    rw [show (∫ w, F a v w ∂μ) = (a^2)⁻¹ • (∫ w, centered g d 0 (s a v w) (t a v w) ∂μ)
      from integral_smul _ _,←smul_add]
    apply congrArg (fun z : ℂ => (a^2)⁻¹ • z)
    rw [show (∫ w, Err a v w ∂μ) = (∫ w, centered g d (b a v) (s a v w) (t a v w) ∂μ) -
      (∫ w, centered g d 0 (s a v w) (t a v w) ∂μ) from integral_sub (hg₃' v) (hg₁' v)]
    abel
  rw [← integral_add]
  · exact integral_congr_ae (ae_of_all _ hscalar)
  ·
    have mm : Measurable (fun p : Γ × Ω => Err a p.1 p.2) := by
      have ms : Measurable (fun p : Γ × Ω => s a p.1 p.2) :=
        (((mZ.comp measurable_snd).mul ((mT a).comp measurable_fst)).add
          ((mZ.comp measurable_snd).sub_const 1)).const_mul _
      have mt : Measurable (fun p : Γ × Ω => t a p.1 p.2) :=
        ((mZ.comp measurable_snd).const_mul a).mul ((mT a).comp measurable_fst)
      have mb' := (mb a).comp (measurable_fst : Measurable (Prod.fst : Γ × Ω → Γ))
      have md' : Measurable (fun p : Γ × Ω => d (b a p.1)) := md.comp mb'
      have HH := ((((mg.comp (mb'.add ms)).sub (mg.comp (mb'.add mt))).sub ((ms.sub mt).smul md')).sub
        ((mg.comp ms).sub (mg.comp mt)))
      have hEq : (fun p : Γ × Ω => Err a p.1 p.2) =
          ((g ∘ ((b a ∘ Prod.fst) + fun p : Γ × Ω => s a p.1 p.2) -
              g ∘ ((b a ∘ Prod.fst) + fun p : Γ × Ω => t a p.1 p.2) -
            ((fun p : Γ × Ω => s a p.1 p.2) - fun p => t a p.1 p.2) • (fun p => d (b a p.1))) -
              ((g ∘ fun p : Γ × Ω => s a p.1 p.2) - g ∘ fun p => t a p.1 p.2)) := by
        funext p
        change Err a p.1 p.2 =
          (g (b a p.1 + s a p.1 p.2)-g (b a p.1 + t a p.1 p.2)-
          (s a p.1 p.2-t a p.1 p.2) • d (b a p.1))-(g (s a p.1 p.2)-g (t a p.1 p.2))
        simp only [Err,centered,zero_add,h1,smul_zero,sub_zero]
      rw [hEq]
      exact HH
    have hIF : Integrable (fun v => I a v) ν := by
      apply (hIG.const_mul (C*(∫ w, (1+Z w)^2 ∂μ))).mono'
        ((mF a).aestronglyMeasurable.integral_prod_right' (μ := ν) (ν := μ))
      exact ae_of_all _ fun v => (norm_integral_le_of_norm_le (hIZ.const_mul _) (hEnvelope a ha0 ha' v)).trans_eq
        (by rw [integral_const_mul]; ring)
    have hIE : Integrable (fun v => (a^2)⁻¹ • (∫ w, Err a v w ∂μ)) ν := by
      refine (hIG.const_mul (2*C*(∫ w, (1+Z w)^2 ∂μ))).mono'
        ((mm.aestronglyMeasurable.integral_prod_right' (μ := ν) (ν := μ)).const_smul ((a^2)⁻¹:ℝ)) ?_
      -- A direct bound by the sum of the two centred terms.
      apply ae_of_all
      intro v
      have hcI := (hg₃' v).sub (hg₁' v)
      have hiE := (norm_integral_le_integral_norm (f := Err a v) (μ := μ))
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg a))]
      have hiP := hIZ.const_mul (a^2*(2*C*(2*G v+1)))
      have hpt : ∀ᵐ w ∂μ, ‖Err a v w‖≤(a^2*(2*C*(2*G v+1)))*(1+Z w)^2 := by
        filter_upwards [hz,hFloor ha0 ha' v] with w hw hst
        have hbt : 0≤t a v w := by dsimp [t]; have := (hT a v).1; positivity
        have hbs : -a≤s a v w := by
          have H := mul_nonneg ha0.le (add_nonneg (mul_nonneg hw (hT a v).1) hw)
          dsimp [s]; linarith
        have hb' : ell≤b a v := by linarith [hb v]
        have H := shift_bound hC hb' (by linarith [hb v]) (by linarith)
          hell.le hst.1 hst.2 hd he hf hb₂ hb₃
        have Hb := feature_bounds ha0.le hw (hT a v).1 (hT a v).2
        calc
          _ ≤ (2*C*min 1 |b a v|)*(|s a v w| + |t a v w|)*|s a v w-t a v w| := H
          _ ≤ (2*C)*(a*((2*G v+1)*(1+Z w)))*(a*(1+Z w)) := by
            have hC' : 2*C*min 1 |b a v|≤2*C := mul_le_of_le_one_right (by positivity) (min_le_left ..)
            have hG' := hG v
            exact mul_le_mul (mul_le_mul hC' Hb.1 (by positivity) (by positivity)) Hb.2 (by positivity) (by positivity)
          _ = _ := by ring
      calc
        _ ≤ (a^2)⁻¹*(∫ w, (a^2*(2*C*(2*G v+1)))*(1+Z w)^2 ∂μ) :=
          mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hiP hpt) (inv_nonneg.mpr (sq_nonneg a))
        _ = _ := by rw [integral_const_mul]; field_simp
    exact hIE
  · apply (hIG.const_mul (C*(∫ w, (1+Z w)^2 ∂μ))).mono'
      ((mF a).aestronglyMeasurable.integral_prod_right' (μ := ν) (ν := μ))
    exact ae_of_all _ fun v => (norm_integral_le_of_norm_le (hIZ.const_mul _) (hEnvelope a ha0 ha' v)).trans_eq
      (by rw [integral_const_mul]; ring)

end RareRegularDeletion
end

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace RareRegularDeletion
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

theorem regular_gaussian_factor (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Γ) [IsProbabilityMeasure ν]
    (Z : Ω → ℝ) (hZ : ∀ᵐ w ∂μ, 0≤Z w) (hI : Integrable Z μ)
    (hQ : Integrable (fun w => (1+Z w)^2) μ)
    (hz : (∫ w, Z w-1 ∂μ)=0)
    (G : Γ → ℝ) (hG : Integrable G ν) (e : ℂ) :
    (∫ v, ∫ w, (Z w*G v*(Z w-1)+(Z w-1)^2/2) • e ∂μ ∂ν) =
      (((∫ w, (Z w-1)^2 ∂μ)*((∫ v, G v ∂ν)+1/2))) • e := by
  have hI' : Integrable (fun w => Z w-1) μ := hI.sub (integrable_const _)
  have hVarI : Integrable (fun w => (Z w-1)^2) μ := by
    apply hQ.mono' (hI'.aestronglyMeasurable.pow 2)
    filter_upwards [hZ] with w hw
    change ‖(Z w-1)^2‖≤_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  have hCovI : Integrable (fun w => Z w*(Z w-1)) μ := by
    convert hVarI.add hI' using 1
    funext w
    change Z w*(Z w-1) = (Z w-1)^2+(Z w-1)
    ring
  let V := ∫ w, (Z w-1)^2 ∂μ
  have hCov : (∫ w, Z w*(Z w-1) ∂μ)=V := by
    rw [show (fun w => Z w*(Z w-1)) = (fun w => (Z w-1)^2)+(fun w => Z w-1) by
      funext w; change Z w*(Z w-1) = (Z w-1)^2+(Z w-1); ring,
      integral_add' hVarI hI',hz,add_zero]
  have H (v : Γ) : (∫ w, (Z w*G v*(Z w-1)+(Z w-1)^2/2) • e ∂μ) =
      (V*(G v+1/2)) • e := by
    rw [integral_smul_const]
    apply congrArg (fun r : ℝ => r • e)
    simp_rw [show ∀ w, Z w*G v*(Z w-1)=G v*(Z w*(Z w-1)) from fun w => by ring]
    rw [integral_add (hCovI.const_mul _) (hVarI.div_const _),integral_const_mul,integral_div,hCov]
    ring
  simp_rw [H]
  rw [integral_smul_const,integral_const_mul,integral_add hG (integrable_const _)]
  simp [V]

end RareRegularDeletion
end

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace RareRegularDeletion
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem integrable_linear {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsFiniteMeasure μ] (g : ℝ → ℂ) (mg : Measurable g) {K L : ℝ}
    (h : ∀ x, ‖g x‖ ≤ K+L*|x|) (f : Ξ → ℝ) (hf : Integrable f μ) :
    Integrable (fun w => g (f w)) μ := by
  apply ((integrable_const K).add (hf.norm.const_mul L)).mono'
    (mg.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
  exact ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using h (f w)

theorem raw_expect_eq_centered
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hI : Integrable Z μ) (hz : (∫ w, Z w-1 ∂μ)=0)
    (g d : ℝ → ℂ) (mg : Measurable g) {K L : ℝ} (h : ∀ x, ‖g x‖≤K+L*|x|)
    (a b T : ℝ) :
    (∫ w, RareHeavyRawSplit.raw g a (Z w) b T ∂μ) =
      ∫ w, centered g d b (a*(Z w*T+(Z w-1))) (a*Z w*T) ∂μ := by
  let δ (w : Ω) := a*(Z w-1)
  let S (w : Ω) := a*(Z w*T+(Z w-1))
  let W (w : Ω) := a*Z w*T
  have hδ : Integrable δ μ := (hI.sub (integrable_const _)).const_mul a
  have hδ' : (∫ w, δ w ∂μ)=0 := by dsimp [δ]; rw [integral_const_mul,hz,mul_zero]
  have hS : Integrable S μ := ((hI.mul_const T).add (hI.sub (integrable_const 1))).const_mul a
  have hW : Integrable W μ := (hI.const_mul a).mul_const T
  have hX : Integrable (fun w => g (b+S w)-g (b+W w)) μ :=
    (integrable_linear μ g mg h _ ((integrable_const b).add hS)).sub
      (integrable_linear μ g mg h _ ((integrable_const b).add hW))
  have hRaw (w : Ω) : RareHeavyRawSplit.raw g a (Z w) b T = g (b+S w)-g (b+W w) := by
    dsimp [RareHeavyRawSplit.raw,S,W]
    rw [show Z w*(1+T)-1=Z w*T+(Z w-1) by ring]
  have hDiff (w : Ω) : S w-W w=δ w := by dsimp [S,W,δ]; ring
  simp_rw [hRaw]
  change (∫ w, g (b+S w)-g (b+W w) ∂μ) = ∫ w, (g (b+S w)-g (b+W w)-(S w-W w) • d b) ∂μ
  simp_rw [hDiff]
  rw [integral_sub hX (hδ.smul_const _),integral_smul_const,hδ',zero_smul,sub_zero]

end RareRegularDeletion
end
