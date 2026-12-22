module

public import RareEntropyRegularPullback
public import RareEntropyCritical

@[expose] public section

open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology ENNReal
namespace RareEntropyRegular

noncomputable def pathScale {Ω : Type*} (A : ℕ → Ω → ℝ) (q a : ℝ) (w : Ω) : ℝ :=
  ExcursionNonlinearStationary.limit (RareRawHMM.parameter a q)
    (fun j => (1-a)⁻¹ * A (j+1) w) / RareRawHMM.parameter a q

noncomputable def affineScale {Ω : Type*} (A : ℕ → Ω → ℝ) (a : ℝ) (w : Ω) : ℝ :=
  ∑' n, ∏ i ∈ Finset.range (n+1), (1-a)⁻¹ * A (i+1) w

theorem pathScale_envelope {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (A j)) (hn : ∀ j w, 0 ≤ A j w)
    (hi : iIndepFun A μ) (hd : ∀ j, Measure.map (A j) μ = Measure.map (A 0) μ)
    (hAi : Integrable (A 0) μ) (hA2i : Integrable (fun w => (A 0 w)^2) μ)
    {q m₂ : ℝ} (hq : 0 < q) (hq1 : q < 1) (hm₂ : m₂ < 1)
    (hmean : (∫ w, A 0 w ∂μ) = q) (h₂ : (∫ w, (A 0 w)^2 ∂μ) = m₂) :
    ∃ δ > 0, (δ ≤ q ∧ 2*δ ≤ 1-q) ∧
      Integrable (fun w => (affineScale A δ w)^2) μ ∧
      (∀ᵐ w ∂μ, ∀ a ∈ Ioo (0:ℝ) δ, 0 ≤ pathScale A q a w ∧
        pathScale A q a w ≤ affineScale A δ w) ∧
      (∀ᵐ w ∂μ, Tendsto (fun a => pathScale A q a w) (𝓝[>] (0:ℝ))
        (𝓝 (affineScale A 0 w))) := by
  have hm₂₀ : 0 ≤ m₂ := by rw [← h₂]; exact integral_nonneg (fun w => sq_nonneg _)
  have hroot : Real.sqrt m₂ < 1 := (Real.sqrt_lt' zero_lt_one).2 (by linarith)
  let δ := min q (min ((1-q)/2) ((1-Real.sqrt m₂)/2))
  have hδ : 0 < δ := lt_min hq (lt_min (by linarith) (by linarith))
  have hδq : δ ≤ q := min_le_left _ _
  have hδh : 2*δ ≤ 1-q := by
    have hh : δ ≤ (1-q)/2 := (min_le_right q _).trans (min_le_left _ _)
    linarith
  have hδm : δ ≤ (1-Real.sqrt m₂)/2 :=
    (min_le_right q _).trans (min_le_right _ _)
  have hd₁ : 0 < 1-δ := by linarith
  have hbase : m₂ < (1-δ)^2 := by
    have hm₀ := Real.sqrt_nonneg m₂
    have hmpos : Real.sqrt m₂ < 1-δ := by linarith
    have hs := (sq_lt_sq₀ hm₀ hd₁.le).2 hmpos
    rwa [Real.sq_sqrt hm₂₀] at hs
  let Ba : ℝ → ℕ → Ω → ℝ := fun a j w => (1-a)⁻¹*A (j+1) w
  let r₁ := ENNReal.ofReal (q/(1-δ))
  let r₂ := ENNReal.ofReal (m₂/(1-δ)^2)
  have hr₁ : r₁ < 1 := ENNReal.ofReal_lt_one.mpr ((div_lt_one hd₁).2 (by linarith))
  have hr₂ : r₂ < 1 := ENNReal.ofReal_lt_one.mpr ((div_lt_one (sq_pos_of_pos hd₁)).2 hbase)
  have hmm (j) : Measurable (Ba δ j) := measurable_const.mul (hm (j+1))
  have hnn (j w) : 0 ≤ Ba δ j w := mul_nonneg (inv_nonneg.mpr hd₁.le) (hn _ _)
  have hiB : iIndepFun (Ba δ) μ := (hi.precomp (show Function.Injective (fun j : ℕ => j+1) from Nat.succ_injective)).comp (fun _ z => (1-δ)⁻¹*z) (fun _ => measurable_const.mul measurable_id)
  have hrM₁ (j : ℕ) : (∫⁻ w, ENNReal.ofReal (Ba δ j w) ∂μ) = r₁ := by
    have hEq : (∫⁻ w, ENNReal.ofReal (A (j+1) w) ∂μ) = ENNReal.ofReal q := by
      rw [← lintegral_map ENNReal.measurable_ofReal (hm (j+1)),hd (j+1),
        lintegral_map ENNReal.measurable_ofReal (hm 0), ← hmean,
        ofReal_integral_eq_lintegral_ofReal hAi (.of_forall (hn 0))]
    simp only [Ba, ENNReal.ofReal_mul (inv_nonneg.mpr hd₁.le)]
    rw [lintegral_const_mul _ (hm (j+1)).ennreal_ofReal, hEq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hd₁.le)]
    congr 1
    ring
  have hrM₂ (j : ℕ) : (∫⁻ w, ENNReal.ofReal ((Ba δ j w)^2) ∂μ) = r₂ := by
    let f : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (v^2)
    have hf : Measurable f := (measurable_id.pow_const _).ennreal_ofReal
    have hEq : (∫⁻ w, f (A (j+1) w) ∂μ) = ENNReal.ofReal m₂ := by
      rw [← lintegral_map hf (hm (j+1)),hd (j+1), lintegral_map hf (hm 0)]
      change (∫⁻ w, ENNReal.ofReal ((A 0 w)^2) ∂μ) = _
      rw [← h₂, ofReal_integral_eq_lintegral_ofReal hA2i (.of_forall (fun w => sq_nonneg _))]
    simp only [Ba,mul_pow,ENNReal.ofReal_mul (sq_nonneg ((1-δ)⁻¹))]
    have hf' : Measurable (fun w => ENNReal.ofReal ((A (j+1) w)^2)) := hf.comp (hm _)
    rw [lintegral_const_mul _ hf',show (∫⁻ w, ENNReal.ofReal ((A (j+1) w)^2) ∂μ) =
      ENNReal.ofReal m₂ from hEq,← ENNReal.ofReal_mul (sq_nonneg ((1-δ)⁻¹))]
    congr 1
    rw [inv_pow, div_eq_mul_inv, mul_comm] 
  obtain ⟨hS,hI⟩ := iid_affine_square_envelope μ (Ba δ) hmm hnn hiB r₁ r₂ hr₁ hr₂ hrM₁ hrM₂
  let t := fun a : ℝ => RareRawHMM.parameter a q
  have ht (a : ℝ) : t a = ((1-q)/q)*a/(1-a) := by
    dsimp [t,RareRawHMM.parameter]
    rw [div_mul_eq_mul_div,div_div]
  have haBound (a : ℝ) (ha : a ∈ Ioo 0 δ) (j w) :
      0 ≤ Ba a j w ∧ Ba a j w ≤ Ba δ j w := by
    have ha₁ : 0 < 1-a := by linarith [ha.2]
    exact ⟨mul_nonneg (inv_nonneg.mpr ha₁.le) (hn _ _),
      mul_le_mul_of_nonneg_right (inv_anti₀ hd₁ (by linarith [ha.2])) (hn _ _)⟩
  have hta (a : ℝ) (ha : a ∈ Ioo 0 δ) : t a ∈ Ioc (0:ℝ) 1 := by
    have ha₁ : 0 < 1-a := by linarith [ha.2]
    rw [ht]
    have hC := div_pos (sub_pos.mpr hq1) hq
    refine ⟨div_pos (mul_pos hC ha.1) ha₁,?_⟩
    apply (div_le_one ha₁).2
    have hb : a ≤ q := ha.2.le.trans hδq
    have hcm : ((1-q)/q)*a ≤ ((1-q)/q)*q := mul_le_mul_of_nonneg_left hb hC.le
    rw [div_mul_cancel₀ _ hq.ne'] at hcm
    linarith
  have hEv : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), a ∈ Ioo 0 δ := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s:=Ioi 0),
      (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with a ha hlt
    exact ⟨ha,hlt⟩
  refine ⟨δ,hδ,⟨hδq,hδh⟩,hI,?_,?_⟩
  · filter_upwards [hS] with w hw
    intro a ha
    have htb := hta a ha
    have hc : t a ∈ Icc (0:ℝ) 1 := ⟨htb.1.le,htb.2⟩
    refine ⟨div_nonneg (ExcursionNonlinearStationary.limit_nonneg hc _
      (fun j => (haBound a ha j w).1)) htb.1.le,?_⟩
    change ExcursionNonlinearStationary.limit (t a) (fun j => Ba a j w)/t a ≤ _
    apply (div_le_iff₀ htb.1).2
    rw [mul_comm (affineScale A δ w)]
    have hlim := ExcursionNonlinearStationary.pull_tendsto hc _ (fun j => (haBound a ha j w).1)
    have htend := affinePrefix_tendsto_sum (fun j => Ba δ j w) hw
    exact le_of_tendsto_of_tendsto' hlim (htend.const_mul (t a)) (fun n => by
      change _ ≤ t a * nPull 0 n (fun j => Ba δ j w)
      have h₁ := ExcursionNonlinearStationary.pull_le_affine_prefix hc _ (fun j => (haBound a ha j w).1) n
      rw [← nPull_zero_eq_affine] at h₁
      apply h₁.trans
      apply mul_le_mul_of_nonneg_left _ htb.1.le
      rw [nPull_zero_eq_affine,nPull_zero_eq_affine]
      exact sub_le_sub_right (Finset.sum_le_sum (fun k _ =>
        Finset.prod_le_prod₀ (fun i _ => (haBound a ha i w).1)
          (fun i _ => (haBound a ha i w).2))) _)
  · filter_upwards [hS] with w hw
    have htlim : Tendsto t (𝓝[>] (0:ℝ)) (𝓝 0) := by
      rw [funext ht]
      exact (RareEntropyCritical.physical_t_right (div_pos (sub_pos.mpr hq1) hq)).mono_right nhdsWithin_le_nhds
    have hc : ∀ j, Tendsto (fun a => Ba a j w) (𝓝[>] (0:ℝ)) (𝓝 (A (j+1) w)) := by
      intro j
      have hh : ContinuousAt (fun a : ℝ => (1-a)⁻¹*A (j+1) w) 0 :=
        ((continuousAt_const.sub continuousAt_id).inv₀ (show (1:ℝ)-0 ≠ 0 by norm_num)).mul continuousAt_const
      simpa [Ba] using hh.tendsto.mono_left nhdsWithin_le_nhds
    have hvalid : ∀ᶠ a in 𝓝[>] (0:ℝ),
        t a ∈ Ioc (0:ℝ) 1 ∧ ∀ j, 0 ≤ Ba a j w ∧ Ba a j w ≤ Ba δ j w := hEv.mono (fun a ha => ⟨hta a ha, fun j => haBound a ha j w⟩)
    have hAb (j) : A (j+1) w ≤ Ba δ j w := by
      change A (j+1) w ≤ (1-δ)⁻¹*A (j+1) w
      nth_rw 1 [← one_mul (A (j+1) w)]
      exact mul_le_mul_of_nonneg_right ((one_le_inv₀ hd₁).2 (by linarith)) (hn _ _)
    simpa [pathScale,affineScale,t,Ba] using
      normalized_pullback_convergence (𝓝[>] (0:ℝ)) t htlim (fun a j => Ba a j w)
        (fun j => A (j+1) w) (fun j => Ba δ j w) (fun j => hn _ _) hAb hc hvalid hw

end RareEntropyRegular
