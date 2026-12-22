module

public import ExcursionAffineDistribution

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace RareAffineSecondMoment
open ExcursionPerpetuityAtRoot
noncomputable section

private theorem lintegral_marginal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (mA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ) {p : ℝ}
    (hI : Integrable (fun x => (A 0 x)^p) μ) (i : ℕ) :
    (∫⁻ x, ENNReal.ofReal ((A i x)^p) ∂μ) =
      ENNReal.ofReal (∫ x, (A 0 x)^p ∂μ) := by
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x^p)
  have mf : Measurable f := (measurable_id.pow_const _).ennreal_ofReal
  change (∫⁻ x, f (A i x) ∂μ) = _
  rw [← lintegral_map mf (mA i),hd,lintegral_map mf (mA 0)]
  exact (ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ fun x => Real.rpow_nonneg (ha 0 x) _)).symm

theorem perpetuity_integrable_of_subcritical {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (mA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    {p : ℝ} (hp : 0 < p) (hI : Integrable (fun x => (A 0 x)^p) μ)
    (hsub : (∫ x, (A 0 x)^p ∂μ) < 1) :
    Integrable (fun x => (perpetuity A x)^p) μ := by
  let r := ENNReal.ofReal (∫ x, (A 0 x)^p ∂μ)
  have hr : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (1:ℝ))).2 hsub
  let Q (n : ℕ) (x : Ω) := ∏ i ∈ Finset.range n, A i x
  have hQm (n : ℕ) : Measurable (Q n) := Finset.measurable_prod _ (fun i _ => mA i)
  have hQn (n : ℕ) (x : Ω) : 0 ≤ Q n x := Finset.prod_nonneg (fun i _ => ha i x)
  have hQ (n : ℕ) : (∫⁻ x, ENNReal.ofReal ((Q n x)^p) ∂μ) ≤ r^n :=
    (ExcursionPrefixAE.iid_prefix_moment μ A p hp.le mA ha hi r
      (lintegral_marginal μ A mA ha hd hI) n).le
  rcases le_total p 1 with h | h
  · exact ExcursionSmallLp.integrable_small_rpow_tsum_geometric μ Q p hp h hQm hQn r hr hQ
  · exact ExcursionLp.integrable_rpow_tsum_geometric μ p h Q hQm hQn r hr hQ

theorem prefix_tendsto_of_first_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (mA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hI : Integrable (A 0) μ) (hsub : (∫ x, A 0 x ∂μ) < 1) :
    ∀ᵐ x ∂μ, Tendsto (fun n => partialSum A n x) atTop (𝓝 (perpetuity A x)) := by
  let r := ENNReal.ofReal (∫ x, A 0 x ∂μ)
  have hr : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (1:ℝ))).2 hsub
  have h : Integrable (fun x => (A 0 x)^(1:ℝ)) μ := by simpa using hI
  have hm (n : ℕ) : (∫⁻ x, ENNReal.ofReal ((A n x)^(1:ℝ)) ∂μ) = r := by
    simpa only [Real.rpow_one,r] using lintegral_marginal μ A mA ha hd h n
  exact ExcursionPrefixAE.iid_perpetuity_converges μ A 1 zero_le_one le_rfl mA ha hi r hr hm

theorem affine_joint_of_first_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ) (mA : ∀ i, Measurable (A i))
    (ha : ∀ i x, 0 ≤ A i x) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hI : Integrable (A 0) μ) (hsub : (∫ x, A 0 x ∂μ) < 1) :
    let B : ℕ → Ω → ℝ := fun i => A (i+1)
    (∀ᵐ x ∂μ, Tendsto (fun n => partialSum B n x) atTop (𝓝 (perpetuity B x))) ∧
    perpetuity A =ᵐ[μ] (fun x => 1+A 0 x*perpetuity B x) ∧
    Measure.map (perpetuity A) μ = Measure.map (perpetuity B) μ := by
  let B : ℕ → Ω → ℝ := fun i => A (i+1)
  have mB (i : ℕ) : Measurable (B i) := mA (i+1)
  have hB (i : ℕ) (x : Ω) : 0 ≤ B i x := ha (i+1) x
  have hiB : iIndepFun B μ := hi.precomp (fun a b h => by omega)
  have hdB (i : ℕ) : Measure.map (B i) μ = Measure.map (B 0) μ :=
    (hd (i+1)).trans (hd 1).symm
  have hB0 : Measure.map (B 0) μ = Measure.map (A 0) μ := hd 1
  have hBI : Integrable (B 0) μ := by
    apply (integrable_map_measure measurable_id.aestronglyMeasurable (mB 0).aemeasurable).1
    rw [hB0]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable (mA 0).aemeasurable).2 hI
  have hb : (∫ x, B 0 x ∂μ) = ∫ x, A 0 x ∂μ := by
    change (∫ x, id (B 0 x) ∂μ) = ∫ x, id (A 0 x) ∂μ
    rw [← integral_map (mB 0).aemeasurable measurable_id.aestronglyMeasurable, hB0,
      integral_map (mA 0).aemeasurable measurable_id.aestronglyMeasurable]
  have h₁ := prefix_tendsto_of_first_moment μ A mA ha hi hd hI hsub
  have h₂ := prefix_tendsto_of_first_moment μ B mB hB hiB hdB hBI (hb ▸ hsub)
  refine ⟨h₂,?_,?_⟩
  · filter_upwards [h₁,h₂] with x hx hbx
    have he (n : ℕ) : partialSum A (n+1) x = 1 + A 0 x*partialSum B n x := by
      unfold partialSum
      rw [Finset.sum_range_succ']
      simp [Finset.prod_range_succ', ← Finset.mul_sum, B,add_comm,mul_comm]
    apply tendsto_nhds_unique (hx.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def,he] using tendsto_const_nhds.add (tendsto_const_nhds.mul hbx)
  · have hm (C : ℕ → Ω → ℝ) (hC : ∀ i, Measurable (C i)) : Measurable (perpetuity C) :=
      ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval hC)
    have hmono (C : ℕ → Ω → ℝ) (hc : ∀ i x, 0 ≤ C i x) (x : Ω) :
        Monotone (fun n => partialSum C n x) := by
      intro n m hnm
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hnm)
        (fun j _ _ => Finset.prod_nonneg fun i _ => hc i x)
    exact ExcursionAffine.map_limits_eq_of_same_prefix_laws (partialSum A) (partialSum B)
      (perpetuity A) (perpetuity B) (ExcursionAffine.measurable_partialSum A mA)
      (ExcursionAffine.measurable_partialSum B mB) (hm A mA) (hm B mB)
      (hmono A ha) (hmono B hB) h₁ h₂
      (ExcursionAffine.partialSum_map_eq_of_same_marginals A B mA mB hi hiB
        (fun i => (hd i).trans (hd (i+1)).symm))

/-- Exact affine moments with the first multiplier shifted out, as used by the
actual pullback stationary ratio. No moment-root existence is assumed. -/
theorem iid_affine_first_second {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ) (mA : ∀ i, Measurable (A i))
    (ha : ∀ i x, 0 ≤ A i x) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hI : Integrable (A 0) μ) (hI₂ : Integrable (fun x => (A 0 x)^2) μ)
    {q r : ℝ} (hq : (∫ x, A 0 x ∂μ) = q) (hr : (∫ x, (A 0 x)^2 ∂μ) = r)
    (hq1 : q < 1) (hr1 : r < 1) :
    let X := fun x => ∑' n, ∏ i ∈ Finset.range (n+1), A (i+1) x
    Integrable X μ ∧ Integrable (fun x => (X x)^2) μ ∧
      (∫ x, X x ∂μ) = q/(1-q) ∧
      (∫ x, (X x)^2 ∂μ) = r*(1+q)/((1-q)*(1-r)) := by
  let H := perpetuity A
  let B : ℕ → Ω → ℝ := fun i => A (i+1)
  let K := perpetuity B
  let X := fun x => ∑' n, ∏ i ∈ Finset.range (n+1), A (i+1) x
  obtain ⟨hconv,hrec,hmap⟩ := affine_joint_of_first_moment μ A mA ha hi hd hI (hq ▸ hq1)
  have mH : Measurable H := ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval mA)
  have mK : Measurable K := ExcursionAffine.measurable_perpetuity.comp
    (Measurable.of_eval fun i => mA (i+1))
  have iH : Integrable H μ := by
    have h := perpetuity_integrable_of_subcritical μ A mA ha hi hd (p := (1:ℝ)) (by norm_num)
      (by simpa using hI) (by simpa [hq] using hq1)
    simpa only [H,Real.rpow_one] using h
  have iH₂ : Integrable (fun x => (H x)^2) μ := by
    have h := perpetuity_integrable_of_subcritical μ A mA ha hi hd (p := (2:ℝ)) (by norm_num)
      (by simpa using hI₂) (by simpa [hr] using hr1)
    simpa only [H,Real.rpow_two] using h
  have iK : Integrable K μ := by
    have h := (integrable_map_measure measurable_id.aestronglyMeasurable mH.aemeasurable).2 iH
    rw [show Measure.map H μ = Measure.map K μ from hmap] at h
    exact (integrable_map_measure measurable_id.aestronglyMeasurable mK.aemeasurable).1 h
  have mp : Measurable (fun x : ℝ => x^2) := measurable_id.pow_const _
  have iK₂ : Integrable (fun x => (K x)^2) μ := by
    have h := (integrable_map_measure mp.aestronglyMeasurable mH.aemeasurable).2 iH₂
    rw [show Measure.map H μ = Measure.map K μ from hmap] at h
    exact (integrable_map_measure mp.aestronglyMeasurable mK.aemeasurable).1 h
  have hFK {f : ℝ → ℝ} (mf : Measurable f) : (∫ x, f (K x) ∂μ) = ∫ x, f (H x) ∂μ := by
    rw [← integral_map mK.aemeasurable mf.aestronglyMeasurable,
      ← (show Measure.map H μ = Measure.map K μ from hmap),
      integral_map mH.aemeasurable mf.aestronglyMeasurable]
  have eq₁ : (∫ x, K x ∂μ) = ∫ x, H x ∂μ := hFK (f := id) measurable_id
  have eq₂ : (∫ x, (K x)^2 ∂μ) = ∫ x, (H x)^2 ∂μ := hFK mp
  have hInd : IndepFun (A 0) K μ := ExcursionAffine.head_indep_perpetuity_tail A mA hi
  have hInd₂ := hInd.comp mp mp
  have hpI : Integrable (fun x => A 0 x*K x) μ := hInd.integrable_mul hI iK
  have hp₂I : Integrable (fun x => (A 0 x)^2*(K x)^2) μ :=
    hInd₂.integrable_mul hI₂ iK₂
  have hp₁ : (∫ x, A 0 x*K x ∂μ) = q*(∫ x, H x ∂μ) := by
    simpa only [Pi.mul_apply,hq,eq₁] using
      hInd.integral_mul_eq_mul_integral hI.aestronglyMeasurable iK.aestronglyMeasurable
  have hp₂ : (∫ x, (A 0 x)^2*(K x)^2 ∂μ) = r*(∫ x, (H x)^2 ∂μ) := by
    have hh := hInd₂.integral_mul_eq_mul_integral hI₂.aestronglyMeasurable iK₂.aestronglyMeasurable
    simpa only [Pi.mul_apply,Function.comp_apply,hr,eq₂] using hh
  have hh₁ : (∫ x, H x ∂μ) = 1+q*(∫ x, H x ∂μ) := by
    calc
      _ = ∫ x, (1:ℝ)+A 0 x*K x ∂μ := integral_congr_ae hrec
      _ = (∫ _ : Ω, (1:ℝ) ∂μ) + ∫ x, A 0 x*K x ∂μ :=
        integral_add (integrable_const _) hpI
      _ = _ := by simp [hp₁,Measure.real]
  have hh₂ : (∫ x, (H x)^2 ∂μ) = 1+2*(q*(∫ x, H x ∂μ))+r*(∫ x, (H x)^2 ∂μ) := by
    have he : (fun x => (H x)^2) =ᵐ[μ] fun x => (1:ℝ)+2*(A 0 x*K x)+(A 0 x)^2*(K x)^2 := by
      filter_upwards [hrec] with x hx
      rw [show H x = 1+A 0 x*K x from hx]
      ring
    have htwo : Integrable (fun x => 2*(A 0 x*K x)) μ := hpI.const_mul 2
    have hone : Integrable (fun _ : Ω => (1:ℝ)) μ := integrable_const _
    calc
      _ = ∫ x, (1:ℝ)+2*(A 0 x*K x)+(A 0 x)^2*(K x)^2 ∂μ := integral_congr_ae he
      _ = (∫ x, (1:ℝ)+2*(A 0 x*K x) ∂μ) + ∫ x, (A 0 x)^2*(K x)^2 ∂μ :=
        integral_add (hone.add htwo) hp₂I
      _ = _ := by
        rw [integral_add hone htwo,integral_const_mul,hp₁,hp₂]
        simp [Measure.real]
  have hm₁ : (∫ x, H x ∂μ) = 1/(1-q) := (eq_div_iff (sub_pos.mpr hq1).ne').2 (by linarith)
  have hm₂ : (∫ x, (H x)^2 ∂μ) = (1+q)/((1-q)*(1-r)) := by
    rw [hm₁] at hh₂
    apply (eq_div_iff (mul_ne_zero (sub_pos.mpr hq1).ne' (sub_pos.mpr hr1).ne')).2
    have h := congrArg (fun z => (1-q)*z) hh₂
    field_simp [(sub_pos.mpr hq1).ne'] at h
    nlinarith only [h]
  have hX : X =ᵐ[μ] fun x => K x-1 := by
    filter_upwards [hconv] with x hx
    let P (n : ℕ) := ∏ i ∈ Finset.range n, B i x
    have hPx : HasSum P (K x) :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun n => Finset.prod_nonneg (fun i _ => ha (i+1) x)) _).2 hx
    have h := hPx.summable.sum_add_tsum_nat_add 1
    change (∑ i ∈ Finset.range 1, P i) + (∑' n, P (n+1)) = K x at h
    simp only [Finset.sum_range_one,P,Finset.prod_range_zero] at h
    change X x = _
    dsimp only [X,B] at h ⊢
    linarith
  have hX' : (fun x => X x^2) =ᵐ[μ] fun x => (K x-1)^2 :=
    hX.mono fun x hx => congrArg (fun u : ℝ => u^2) hx
  have hE₁ : (∫ x, K x-1 ∂μ) = q/(1-q) := by
    rw [integral_sub iK (integrable_const _),eq₁,hm₁,integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    field_simp [(sub_pos.mpr hq1).ne']
    ring
  have hE₂ : (∫ x, (K x-1)^2 ∂μ) = r*(1+q)/((1-q)*(1-r)) := by
    have hshift : (∫ x, (K x-1)^2 ∂μ) = ∫ x, (H x-1)^2 ∂μ :=
      hFK ((measurable_id.sub measurable_const).pow_const _)
    rw [hshift,integral_congr_ae (show (fun x => (H x-1)^2) =ᵐ[μ] fun x => (A 0 x)^2*(K x)^2 from by
      filter_upwards [hrec] with x hx
      rw [show H x = 1+A 0 x*K x from hx]
      ring),hp₂,hm₂,mul_div_assoc]
  have hKdiff : Integrable (fun x => (K x-1)^2) μ := by
    have h' := ((iK₂.sub (iK.const_mul (2:ℝ))).add (integrable_const (1:ℝ)))
    exact h'.congr (ae_of_all _ fun x => by
      change (K x)^2 - 2*K x + 1 = (K x-1)^2
      ring)
  exact ⟨(iK.sub (integrable_const _)).congr hX.symm, hKdiff.congr hX'.symm,
    (integral_congr_ae hX).trans hE₁,(integral_congr_ae hX').trans hE₂⟩

end
end RareAffineSecondMoment
