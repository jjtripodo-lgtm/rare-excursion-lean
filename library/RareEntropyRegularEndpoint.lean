module

public import RareEntropyRegularLog
public import RareEntropyRegularPhysical
public import RareAffineSecondMoment
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace RareEntropyRegular

theorem regular_DCT {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {l : Filter ι} [l.IsCountablyGenerated]
    (W : ι → Ω → ℝ) (X E : Ω → ℝ) (t : ι → ℝ)
    (ht : Tendsto t l (𝓝 0)) (htn : ∀ᶠ a in l, 0 ≤ t a)
    (hWm : ∀ᶠ a in l, Measurable (W a))
    (hWX : ∀ᵐ w ∂μ, Tendsto (fun a => W a w) l (𝓝 (X w)))
    (hEi : Integrable E μ) (hE2i : Integrable (fun w => E w^2) μ)
    (hWb : ∀ᶠ a in l, ∀ᵐ w ∂μ, 0 ≤ W a w ∧ W a w ≤ E w)
    (hWnw : ∀ᵐ w ∂μ, ∀ᶠ a in l, 0 ≤ W a w) :
    Tendsto (fun a => ∫ w, W a w*(1+W a w)/(1+t a*W a w) ∂μ) l (𝓝 (∫ w, X w+X w^2 ∂μ)) ∧
    Tendsto (fun a => ∫ w, W a w^2*ψ (t a*W a w) ∂μ) l (𝓝 (∫ w, X w^2/2 ∂μ)) := by
  constructor
  · apply tendsto_integral_filter_of_dominated_convergence (fun w => E w + E w^2)
    · filter_upwards [hWm] with a hm
      exact ((hm.mul (measurable_const.add hm)).div
        (measurable_const.add (measurable_const.mul hm))).aestronglyMeasurable
    · filter_upwards [htn,hWb] with a ha hb
      filter_upwards [hb] with w hw
      have hn : 0 ≤ W a w*(1+W a w)/(1+t a*W a w) :=
        div_nonneg (mul_nonneg hw.1 (by linarith)) (by linarith [mul_nonneg ha hw.1])
      rw [Real.norm_eq_abs,abs_of_nonneg hn]
      calc
        _ ≤ W a w*(1+W a w) := div_le_self (mul_nonneg hw.1 (by linarith))
          (by linarith [mul_nonneg ha hw.1])
        _ ≤ _ := by nlinarith [sq_le_sq₀ hw.1 (hw.1.trans hw.2) |>.2 hw.2]
    · exact hEi.add hE2i
    · filter_upwards [hWX] with w hw
      have he := (hw.mul ((tendsto_const_nhds (x := (1:ℝ))).add hw)).div
        ((tendsto_const_nhds (x := (1:ℝ))).add (ht.mul hw)) (show (1:ℝ)+0*X w ≠ 0 by norm_num)
      convert he using 2; ring
  · apply tendsto_integral_filter_of_dominated_convergence (fun w => E w^2/2)
    · filter_upwards [hWm] with a hm
      exact ((hm.pow_const _).mul (ψ_measurable.comp (measurable_const.mul hm))).aestronglyMeasurable
    · filter_upwards [htn,hWb] with a ha hb
      filter_upwards [hb] with w hw
      have hh := ψ_bounds (mul_nonneg ha hw.1)
      have hψ : 0 ≤ ψ (t a*W a w) := le_trans
        (div_nonneg zero_le_one (mul_nonneg (by norm_num) (add_nonneg zero_le_one (mul_nonneg ha hw.1)))) hh.1
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) hψ)]
      have hu := mul_le_mul_of_nonneg_left hh.2 (sq_nonneg (W a w))
      have hsq := (sq_le_sq₀ hw.1 (hw.1.trans hw.2)).2 hw.2
      nlinarith
    · exact hE2i.div_const _
    · filter_upwards [hWX,hWnw] with w hw hn
      have hT : Tendsto (fun a => t a * W a w) l (𝓝[≥] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨by simpa only [zero_mul] using ht.mul hw,?_⟩
        filter_upwards [htn,hn] with a ha hb
        exact mul_nonneg ha hb
      have he := (hw.pow 2).mul (ψ_tendsto.comp hT)
      simpa only [Function.comp_apply,div_eq_mul_inv,one_mul] using he

theorem regular_scalar_term {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (fun a : ℝ => (-Real.log (1-a) -
      (((q/(1-a))/(1-q/(1-a))) * RareRawHMM.parameter a q))/(a^2))
      (𝓝[>] (0:ℝ)) (𝓝 (1/2 - (2-q)/(1-q))) := by
  have hx : Tendsto (fun a : ℝ => a/(1-a)) (𝓝[>] (0:ℝ)) (𝓝[≥] (0:ℝ)) :=
    (RareEntropyCritical.physical_t_right (c:=1) zero_lt_one).mono_right
      (nhdsWithin_mono _ Ioi_subset_Ici_self) |>.congr' (.of_forall (by intro a; rw [one_mul]))
  have hj : Tendsto (fun a : ℝ => (1-a)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h : ContinuousAt (fun a : ℝ => (1-a)⁻¹) (0:ℝ) :=
      (continuousAt_const.sub continuousAt_id).inv₀ (show (1:ℝ)-0 ≠ 0 by norm_num)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hk : Tendsto (fun a : ℝ => ((1-a)*(1-a-q))⁻¹) (𝓝[>] (0:ℝ)) (𝓝 ((1-q)⁻¹)) := by
    have h : ContinuousAt (fun a : ℝ => ((1-a)*(1-a-q))⁻¹) (0:ℝ) :=
      ((continuousAt_const.sub continuousAt_id).mul
        ((continuousAt_const.sub continuousAt_id).sub continuousAt_const)).inv₀
          (by change (1-0:ℝ)*(1-0-q) ≠ 0
              simpa using (sub_pos.mpr hq1).ne')
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have h := (hk.neg.sub ((hj.pow 2).mul (ψ_tendsto.comp hx)))
  simp only [one_pow,one_mul] at h
  rw [show (1:ℝ)/2-(2-q)/(1-q) = -(1-q)⁻¹-1/2 by
    field_simp [(sub_pos.mpr hq1).ne']; ring]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
    (eventually_lt_nhds (show (0:ℝ)<(1-q)/2 by linarith)).filter_mono nhdsWithin_le_nhds] with a ha ha₀
  have ha' : 0 < a := ha
  have ha₁ : 0 < 1-a := by linarith
  have ha₂ : 0 < 1-a-q := by linarith
  let x := a/(1-a)
  have hx₀ : 0 ≤ x := div_nonneg ha'.le ha₁.le
  have he : -Real.log (1-a) = x-x^2*ψ x := by
    rw [← ψ_exact hx₀,← Real.log_inv]
    congr 1
    dsimp [x]
    field_simp [ha₁.ne']
    ring
  have hd : x - (q/(1-a)/(1-q/(1-a)))*RareRawHMM.parameter a q =
      -(a^2)*((1-a)*(1-a-q))⁻¹ := by
    dsimp [x,RareRawHMM.parameter]
    rw [show 1-q/(1-a)=(1-a-q)/(1-a) by field_simp]
    field_simp [hq.ne',ha₁.ne',ha₂.ne']
    ring
  rw [he,show x-x^2*ψ x-(q/(1-a)/(1-q/(1-a)))*RareRawHMM.parameter a q =
      x-(q/(1-a)/(1-q/(1-a)))*RareRawHMM.parameter a q - x^2*ψ x by ring,hd]
  change -((1-a)*(1-a-q))⁻¹-(1-a)⁻¹^2*ψ x = _
  rw [sub_div,neg_mul,neg_div,mul_div_cancel_left₀ _ (pow_ne_zero _ ha'.ne')]
  have hxx : x^2*ψ x/a^2 = (1-a)⁻¹^2*ψ x := by
    apply (div_eq_iff (pow_ne_zero _ ha'.ne')).2
    rw [show x = a*(1-a)⁻¹ by rfl]
    ring
  rw [hxx]

theorem actual_regular_reverse_rate_of_affine {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hm : ∀ j, Measurable (A j)) (hn : ∀ j w, 0 ≤ A j w)
    (hi : iIndepFun A μ) (hd : ∀ j, Measure.map (A j) μ = Measure.map (A 0) μ)
    (hAi : Integrable (A 0) μ) (hA2i : Integrable (fun w => (A 0 w)^2) μ)
    {q m₂ : ℝ} (hq : 0 < q) (hq1 : q < 1) (hm₂ : m₂ < 1)
    (hmean : (∫ w, A 0 w ∂μ) = q) (h₂ : (∫ w, (A 0 w)^2 ∂μ) = m₂)
    (hXi : Integrable (affineScale A 0) μ)
    (hX2i : Integrable (fun w => (affineScale A 0 w)^2) μ)
    (hX1 : (∫ w, affineScale A 0 w ∂μ) = q/(1-q))
    (hX2 : (∫ w, (affineScale A 0 w)^2 ∂μ) = m₂*(1+2*(q/(1-q)))/(1-m₂)) :
    let d := fun a : ℝ => -Real.log (1-a) -
      ExcursionPhysicalLambda.stationaryRate μ (fun i w => (1-a)⁻¹*A i w)
        (RareRawHMM.parameter a q)
    Tendsto (fun a => d a/a^2) (𝓝[>] (0:ℝ))
      (𝓝 ((1+q)*(m₂-q^2)/(2*q^2*(1-q)*(1-m₂)))) := by
  dsimp only
  let t := fun a : ℝ => RareRawHMM.parameter a q
  let r := fun a : ℝ => q/(1-a)
  let C := (1-q)/q
  let W := pathScale A q
  let X := affineScale A 0
  let Ba : ℝ → ℕ → Ω → ℝ := fun a i w => (1-a)⁻¹*A i w
  let d := fun a : ℝ => -Real.log (1-a) - ExcursionPhysicalLambda.stationaryRate μ (Ba a) (t a)
  have hC : 0 < C := div_pos (sub_pos.mpr hq1) hq
  have ht (a : ℝ) : t a = C*a/(1-a) := by
    dsimp [t,C,RareRawHMM.parameter]
    rw [div_mul_eq_mul_div,div_div]
  obtain ⟨δ,hδ,hδc,hE2,hWb,hWX⟩ := pathScale_envelope μ A hm hn hi hd hAi hA2i hq hq1 hm₂ hmean h₂
  let E := affineScale A δ
  have hEm : Measurable E := by
    apply Measurable.tsum
    intro n
    exact Finset.measurable_prod _ (fun i _ => measurable_const.mul (hm (i+1)))
  have hEn (w) : 0 ≤ E w :=
    tsum_nonneg (fun n => Finset.prod_nonneg (fun i _ =>
      mul_nonneg (inv_nonneg.mpr (by linarith [hδc.2])) (hn _ _)))
  have hEi : Integrable E μ := by
    apply (hE2.add (integrable_const (1:ℝ))).mono hEm.aestronglyMeasurable
    apply ae_of_all
    intro w
    change ‖E w‖ ≤ ‖E w^2+1‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hEn w),abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (E w-1/2)]
  have hEv : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), a ∈ Ioo 0 δ := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with a ha hlt
    exact ⟨ha,hlt⟩
  have htA (a : ℝ) (ha : a ∈ Ioo 0 δ) : t a ∈ Ioc (0:ℝ) 1 := by
    have ha₁ : 0 < 1-a := by linarith [hδc.2,ha.2]
    rw [ht]
    refine ⟨div_pos (mul_pos hC ha.1) ha₁,?_⟩
    apply (div_le_one ha₁).2
    have hb : a ≤ q := ha.2.le.trans hδc.1
    have hcm : C*a ≤ C*q := mul_le_mul_of_nonneg_left hb hC.le
    dsimp [C] at hcm
    rw [div_mul_cancel₀ _ hq.ne'] at hcm
    linarith
  have hWm (a : ℝ) (ha : a ∈ Ioo 0 δ) : Measurable (W a) := by
    have hta := htA a ha
    exact (ExcursionNonlinearStationary.limit_measurable ⟨hta.1.le,hta.2⟩ _
        (fun j => measurable_const.mul (hm _))
        (fun j w => mul_nonneg (inv_nonneg.mpr (by linarith [hδc.2,ha.2])) (hn _ _))).div_const _
  have htlim : Tendsto t (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [funext ht]
    exact (RareEntropyCritical.physical_t_right hC).mono_right nhdsWithin_le_nhds
  have hWb' : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᵐ w ∂μ, 0 ≤ W a w ∧ W a w ≤ E w :=
    hEv.mono (fun a ha => hWb.mono (fun w hw => hw a ha))
  have hWnw : ∀ᵐ w ∂μ, ∀ᶠ a in 𝓝[>] (0:ℝ), 0 ≤ W a w :=
    hWb.mono (fun w hw => hEv.mono (fun a ha => (hw a ha).1))
  have hD := regular_DCT μ W X E t htlim (hEv.mono (fun a ha => (htA a ha).1.le))
    (hEv.mono hWm) hWX hEi hE2 hWb' hWnw
  let m := q/(1-q)
  let u := m₂*(1+2*m)/(1-m₂)
  have hD₁ : Tendsto (fun a => ∫ w, W a w*(1+W a w)/(1+t a*W a w) ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (m+u)) := by
    have he := integral_add hXi hX2i
    change (∫ w, X w+X w^2 ∂μ) = _ at he
    rw [hX1,hX2] at he
    simpa only [he] using hD.1
  have hD₂ : Tendsto (fun a => ∫ w, W a w^2*ψ (t a*W a w) ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (u/2)) := by
    have he : (∫ w, X w^2/2 ∂μ) = u/2 := by rw [integral_div,hX2]
    simpa only [he] using hD.2
  have hrLim : Tendsto (fun a : ℝ => r a/(1-r a)) (𝓝[>] (0:ℝ)) (𝓝 m) := by
    have hc : ContinuousAt r (0:ℝ) :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (show (1:ℝ)-0 ≠ 0 by norm_num)
    have hh : ContinuousAt (fun a : ℝ => r a/(1-r a)) 0 := hc.div (continuousAt_const.sub hc) (show 1-r 0 ≠ 0 by simpa [r] using (sub_pos.mpr hq1).ne')
    simpa [m,r] using hh.tendsto.mono_left nhdsWithin_le_nhds
  have htRatio : Tendsto (fun a : ℝ => t a/a) (𝓝[>] (0:ℝ)) (𝓝 C) := by
    have hh : ContinuousAt (fun a : ℝ => C/(1-a)) (0:ℝ) :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (show (1:ℝ)-0 ≠ 0 by norm_num)
    have hc : Tendsto (fun a : ℝ => C/(1-a)) (𝓝[>] (0:ℝ)) (𝓝 C) :=
      by simpa only [sub_zero,div_one] using hh.tendsto.mono_left nhdsWithin_le_nhds
    apply hc.congr'
    filter_upwards [hEv] with a ha
    rw [ht]
    field_simp [(show 0 < a from ha.1).ne']
  have hl := (regular_scalar_term hq hq1).add ((htRatio.pow 2).mul ((hrLim.mul hD₁).add hD₂))
  have hcoeff := quadratic_constant hq hq1 hm₂
  change (1:ℝ)/2-(2-q)/(1-q)+C^2*(m*(m+u)+u/2) = _ at hcoeff
  rw [← hcoeff]
  refine hl.congr' ?_
  filter_upwards [hEv,hWb'] with a ha hWa
  have ha₁ : 0 < 1-a := by linarith [hδc.2,ha.2]
  have hr : r a < 1 := (div_lt_one ha₁).2 (by linarith [hδc.2,ha.2])
  have hta := htA a ha
  have hmB i : Measurable (Ba a i) := measurable_const.mul (hm i)
  have hnB i w : 0 ≤ Ba a i w := mul_nonneg (inv_nonneg.mpr ha₁.le) (hn i w)
  have hiB : iIndepFun (Ba a) μ := hi.comp (fun _ z => (1-a)⁻¹*z)
    (fun _ => measurable_const.mul measurable_id)
  have hdB i : Measure.map (Ba a i) μ = Measure.map (Ba a 0) μ := by
    let f : ℝ → ℝ := fun z => (1-a)⁻¹*z
    have hf : Measurable f := measurable_const.mul measurable_id
    change Measure.map (f ∘ A i) μ = Measure.map (f ∘ A 0) μ
    rw [← Measure.map_map hf (hm i), ← Measure.map_map hf (hm 0), hd i]
  have hBi : Integrable (Ba a 0) μ := hAi.const_mul _
  obtain ⟨hWi,hWn,hsta⟩ := actual_normalized_first_moment μ (Ba a) hmB hnB hiB hdB hBi hta
  change Integrable (W a) μ at hWi
  change (∀ w, 0 ≤ W a w) at hWn
  have hWa2 : Integrable (fun w => W a w^2) μ := by
    apply hE2.mono (((hWm a ha).pow_const _).aestronglyMeasurable)
    filter_upwards [hWa] with w hw
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ hw.1 (hw.1.trans hw.2)).2 hw.2
  have hrr : (∫ w, Ba a 0 w ∂μ) = r a := by
    change (∫ w, (1-a)⁻¹*A 0 w ∂μ) = _
    rw [integral_const_mul,hmean]
    dsimp [r]
    ring
  rw [hrr] at hsta
  have eqRate := exact_regular_charge μ (W a) (hWm a ha) hWi hWa2 hWn hta.1.le hr hsta
  have hident (w : Ω) : t a*W a w =
      ExcursionNonlinearStationary.limit (t a) (fun j => Ba a (j+1) w) := by
    change t a * (_ / t a) = _
    rw [mul_comm,div_mul_cancel₀ _ hta.1.ne']
  have hL : (∫ w, Real.log (1+t a*W a w) ∂μ) = ExcursionPhysicalLambda.stationaryRate μ (Ba a) (t a) := by
    simp_rw [hident]
    rfl
  rw [hL] at eqRate
  change (-Real.log (1-a)-(r a/(1-r a))*t a)/a^2 +
    (t a/a)^2*((r a/(1-r a))*(∫ w, W a w*(1+W a w)/(1+t a*W a w) ∂μ) +
      ∫ w, W a w^2*ψ (t a*W a w) ∂μ) = d a/a^2
  rw [show d a = -Real.log (1-a) - ExcursionPhysicalLambda.stationaryRate μ (Ba a) (t a) from rfl,
    eqRate]
  rw [div_pow]
  ring

theorem actual_regular_reverse_rate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hm : ∀ j, Measurable (A j)) (hn : ∀ j w, 0 ≤ A j w)
    (hi : iIndepFun A μ) (hd : ∀ j, Measure.map (A j) μ = Measure.map (A 0) μ)
    (hAi : Integrable (A 0) μ) (hA2i : Integrable (fun w => (A 0 w)^2) μ)
    {q m₂ : ℝ} (hq : 0 < q) (hq1 : q < 1) (hm₂ : m₂ < 1)
    (hmean : (∫ w, A 0 w ∂μ) = q) (h₂ : (∫ w, (A 0 w)^2 ∂μ) = m₂) :
    let d := fun a : ℝ => -Real.log (1-a) -
      ExcursionPhysicalLambda.stationaryRate μ (fun i w => (1-a)⁻¹*A i w)
        (RareRawHMM.parameter a q)
    Tendsto (fun a => d a/a^2) (𝓝[>] (0:ℝ))
      (𝓝 ((1+q)*(m₂-q^2)/(2*q^2*(1-q)*(1-m₂)))) := by
  obtain ⟨hi1,hi2,h1,h2⟩ := RareAffineSecondMoment.iid_affine_first_second
    μ A hm hn hi hd hAi hA2i hmean h₂ hq1 hm₂
  apply actual_regular_reverse_rate_of_affine μ A hm hn hi hd hAi hA2i hq hq1 hm₂ hmean h₂
  · rw [show affineScale A 0 = (fun w => ∑' n, ∏ i ∈ Finset.range (n+1), A (i+1) w) by
      funext w
      simp [affineScale]]
    exact hi1
  · simpa [affineScale] using hi2
  · simpa [affineScale] using h1
  · rw [show (∫ w, affineScale A 0 w ^ 2 ∂μ) =
      (∫ w, (∑' n, ∏ i ∈ Finset.range (n+1), A (i+1) w)^2 ∂μ) by simp [affineScale],h2]
    field_simp [(sub_pos.mpr hq1).ne',(sub_pos.mpr hm₂).ne']
    ring

end RareEntropyRegular
