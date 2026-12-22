module

public import RareRawHeavyPoissonExperiment
public import RareLimitingGaussian

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace RareLimitEntropyJoin
open RareCutoffCompound RareCommonLikelihood RareL2Series RareL2Char
noncomputable section

theorem physical_log_expectation {k R h : ℝ} (hk1 : 1<k) (hk2 : k<2) (hR : 0<R)
    (hh : 0≤h) (g : (ℕ → CountMarks ℝ) → ℝ) (ig : Integrable (fun w => Real.exp (g w)) (fullTape k R))
    (hg : Tendsto (fun n => ∫ w, |Real.exp (shellCutoff k R h n w)-Real.exp (g w)| ∂fullTape k R)
      atTop (𝓝 0)) :
    Integrable g (fullTape k R) ∧
      (∫ w, g w ∂fullTape k R) = ∫ x, logDrift h x ∂RarePoissonIntensity.intensity k R := by
  let PP := shellTape k R
  let P := Measure.infinitePi PP
  let _ : ∀ i, IsProbabilityMeasure (PP i) := fun i => shellTape_prob (zero_lt_one.trans hk1) hR i
  let _ : IsProbabilityMeasure P := fullTape_probability (zero_lt_one.trans hk1) hR
  let X := shellLog k R h
  let d := shellDrift k R h
  let c := ∫ x, logDrift h x ∂RarePoissonIntensity.intensity k R
  let hX := fun i => (shellLog_moments hk1 hk2 hR hh i).1
  let y (i : ℕ) := (coordWeight_memLp PP X hX i).toLp (fun w : ℕ → CountMarks ℝ => X i (w i))
  let U (n : ℕ) : Lp ℝ 2 P := ∑ i ∈ Finset.range n, y i
  obtain ⟨V,hY,hU⟩ := infinitePi_centered_L2 PP X (shellLog_measurable k R h)
    hX (fun i => (shellLog_moments hk1 hk2 hR hh i).2.1) (shellLog_summable hk1 hk2 hR hh)
  have hUL : Tendsto U atTop (𝓝 V) := hU
  let one : Lp ℝ 2 P := (memLp_const (1:ℝ)).toLp (fun _ => 1)
  have hOne : (one : (ℕ → CountMarks ℝ) → ℝ) =ᵐ[P] fun _ => 1 := MemLp.coeFn_toLp _
  have eMean (z : Lp ℝ 2 P) : inner ℝ z one = ∫ w, z w ∂P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hOne] with w hw
    simp [hw]
  have eZero (i : ℕ) : inner ℝ (y i) one = 0 := by
    have eY : (y i : (ℕ → CountMarks ℝ) → ℝ) =ᵐ[P] fun w => X i (w i) := MemLp.coeFn_toLp _
    rw [eMean,integral_congr_ae eY]
    have hs := integral_map (μ := P) (measurable_pi_apply i).aemeasurable
      (shellLog_measurable k R h i).aestronglyMeasurable
    change (∫ z, X i z ∂P.map (fun w => w i)) = _ at hs
    rw [show P.map (fun w => w i) = PP i from Measure.infinitePi_map_eval PP i] at hs
    exact hs.symm.trans (shellLog_moments hk1 hk2 hR hh i).2.1
  have hV : (∫ w, V w ∂P) = 0 := by
    rw [← eMean]
    apply tendsto_nhds_unique ((continuous_id.inner continuous_const).continuousAt.tendsto.comp hUL)
    convert (tendsto_const_nhds (x := (0:ℝ)) : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)) using 1
    funext n
    change inner ℝ (U n) one = 0
    simp [U,sum_inner,eZero]
  have iv : Integrable (fun w => V w) P := (Lp.memLp V).integrable (by norm_num)
  have aeCut (n : ℕ) : (fun w => U n w+d n) =ᵐ[P] shellCutoff k R h n := by
    have hall : ∀ᵐ w ∂P, ∀ i, y i w = X i (w i) :=
      ae_all_iff.2 (fun i => MemLp.coeFn_toLp _)
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n) y,hall] with w hw hwi
    change U n w + d n = (∑ i ∈ Finset.range n, X i (w i)) + d n
    rw [show U n w = _ from hw]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hwi i
  have hp : TendstoInMeasure P (shellCutoff k R h) atTop (fun w => V w+c) :=
    (Lp_real_shift_tendsto P U V d c hUL (shellDrift_tendsto hk1 hk2 hR.le hh)).congr_left aeCut
  have he := RareExponentialLimit.continuous_of_tendstoInMeasure P (shellCutoff k R h) (fun w => V w+c)
    Real.exp Real.continuous_exp (fun n => (shellCutoff_measurable k R h n).exp.aestronglyMeasurable) hp
  have hEg : TendstoInMeasure P (fun n w => Real.exp (shellCutoff k R h n w)) atTop
      (fun w => Real.exp (g w)) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 1) (by simp) (by simp)
    have s := (ENNReal.continuous_ofReal.tendsto 0).comp hg
    rw [ENNReal.ofReal_zero] at s
    refine s.congr ?_
    intro n
    have hfn : Integrable ((fun w => Real.exp (shellCutoff k R h n w)) -
        (fun w => Real.exp (g w))) P := (physical_cutoff_likelihood_integrable hk1 hk2 hR hh n).sub ig
    rw [eLpNorm_one_eq_lintegral_eNorm hfn.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hfn]
    simp only [Function.comp_apply,Pi.sub_apply,Real.norm_eq_abs]
    rfl
  have hAE : g =ᵐ[P] fun w => V w+c := by
    filter_upwards [tendstoInMeasure_ae_unique hEg he] with w hw
    exact Real.exp_injective hw
  refine ⟨(iv.add (integrable_const c)).congr hAE.symm,?_⟩
  change (∫ w, g w ∂P) = c
  rw [integral_congr_ae hAE,integral_add iv (integrable_const c),hV]
  simp [c]

theorem physical_poisson_kl_of_density {k R h : ℝ} (hk1 : 1<k) (hk2 : k<2)
    (hR : 0<R) (hh : 0≤h)
    (g : (ℕ → CountMarks ℝ) → ℝ) (ig : Integrable (fun w => Real.exp (g w)) (fullTape k R))
    (g1 : (∫ w, Real.exp (g w) ∂fullTape k R)=1)
    (hg : Tendsto (fun n => ∫ w, |Real.exp (shellCutoff k R h n w)-Real.exp (g w)| ∂fullTape k R)
      atTop (𝓝 0))
    (L : Measure ℝ → ℝ) (mL : Measurable L)
    (hL : (fun w => Real.exp (g w)) =ᵐ[fullTape k R] (L ∘ shellPointProcess)) :
    let Q := (fullTape k R).map shellPointProcess
    let V := RareGridComparison.reweight Q L
    IsProbabilityMeasure V ∧ (InformationTheory.klDiv Q V).toReal =
      ∫ x, (h*x-Real.log (1+h*x)) ∂RarePoissonIntensity.intensity k R := by
  dsimp only
  let P := fullTape k R
  let Q := P.map shellPointProcess
  let V := RareGridComparison.reweight Q L
  let _ : IsProbabilityMeasure P := fullTape_probability (zero_lt_one.trans hk1) hR
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
    measurable_shellPointProcess.aemeasurable).2 inferInstance
  have iL : Integrable L Q := (integrable_map_measure mL.aestronglyMeasurable
      measurable_shellPointProcess.aemeasurable).2 (ig.congr hL)
  have L1 : (∫ m, L m ∂Q) = 1 := by
    rw [integral_map measurable_shellPointProcess.aemeasurable mL.aestronglyMeasurable]
    exact (integral_congr_ae hL.symm).trans g1
  have hLp : ∀ᵐ m ∂Q, 0 < L m := by
    refine (ae_map_iff measurable_shellPointProcess.aemeasurable
      ((measurableSet_Ioi (a := (0:ℝ))).preimage mL)).2 ?_
    filter_upwards [hL] with w hw
    change Real.exp (g w) = L (shellPointProcess w) at hw
    exact hw ▸ Real.exp_pos _
  have hV : IsProbabilityMeasure V := by
    constructor
    change Q.withDensity (fun x => ENNReal.ofReal (L x)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←
      ofReal_integral_eq_lintegral_ofReal iL (hLp.mono fun _ h => h.le),L1,ENNReal.ofReal_one]
  let _ := hV
  have hQV : Q ≪ V := withDensity_absolutelyContinuous' mL.ennreal_ofReal.aemeasurable
    (hLp.mono fun _ h => (ENNReal.ofReal_pos.mpr h).ne')
  have he : llr Q V =ᵐ[Q] fun m => -Real.log (L m) := by
    have hr : V.rnDeriv Q =ᵐ[Q] fun m => ENNReal.ofReal (L m) :=
      Measure.rnDeriv_withDensity Q mL.ennreal_ofReal
    filter_upwards [hr,neg_llr hQV,hLp] with m hm hneg hpos
    have h' : llr V Q m = Real.log (L m) := by
      rw [llr,hm,ENNReal.toReal_ofReal hpos.le]
    change -llr Q V m = llr V Q m at hneg
    linarith
  obtain ⟨iG,eG⟩ := physical_log_expectation hk1 hk2 hR hh g ig hg
  have eg : (fun w => Real.log (L (shellPointProcess w))) =ᵐ[P] g := by
    filter_upwards [hL] with w hw
    change Real.exp (g w) = L (shellPointProcess w) at hw
    rw [← hw,Real.log_exp]
  have iLog : Integrable (fun m => Real.log (L m)) Q :=
    (integrable_map_measure mL.log.aestronglyMeasurable measurable_shellPointProcess.aemeasurable).2
      (iG.congr eg.symm)
  have iLLR : Integrable (llr Q V) Q := iLog.neg.congr he.symm
  refine ⟨hV,?_⟩
  rw [InformationTheory.toReal_klDiv hQV iLLR,integral_congr_ae he,integral_neg]
  simp only [probReal_univ,add_sub_cancel_right]
  rw [integral_map measurable_shellPointProcess.aemeasurable mL.log.aestronglyMeasurable,
    integral_congr_ae eg,eG,← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by unfold logDrift; ring

theorem poisson_jump_integral_closed {k R h : ℝ} (hk1 : 1<k) (hk2 : k<2)
    (hR : 0<R) (hh : 0≤h) :
    (∫ x, (h*x-Real.log (1+h*x)) ∂RarePoissonIntensity.intensity k R) =
      Real.pi*R*h^k/(k*|Real.sin (Real.pi*k)|) := by
  unfold RarePoissonIntensity.intensity
  have m : Measurable (fun x : ℝ => ENNReal.ofReal (R*x^(-1-k))) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul m (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun x : ℝ => (ENNReal.ofReal (R*x^(-1-k))).toReal • (h*x-Real.log (1+h*x))) =ᵐ[
      volume.restrict (Ioi (0:ℝ))] (fun x => R*((h*x-Real.log (1+h*x))*x^(-1-k))) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    rw [ENNReal.toReal_ofReal (mul_nonneg hR.le (Real.rpow_nonneg (le_of_lt hx) _)),smul_eq_mul]
    ring
  rw [integral_congr_ae he,integral_const_mul,(RarePoissonEntropyMellin.compensated_jump_integral hk1 hk2 hh).2]
  have hs : Real.sin (Real.pi*k) < 0 := by
    have hh0 : 0 < Real.pi*(k-1) := mul_pos Real.pi_pos (sub_pos.mpr hk1)
    have hh1 : Real.pi*(k-1) < Real.pi := by nlinarith [Real.pi_pos]
    have hp := Real.sin_pos_of_pos_of_lt_pi hh0 hh1
    rw [show Real.pi*k = Real.pi*(k-1)+(1:ℕ)*Real.pi by push_cast; ring,
      Real.sin_add_nat_mul_pi]
    simpa using (neg_neg_of_pos hp)
  rw [abs_of_neg hs]
  ring

/-- On the actual observed Poisson point measure (not a surrogate random
variable with the same first two moments), its likelihood tilt has the
literal reverse KL in the manuscript. -/
theorem actual_poisson_limit_reverse_kl {k R h : ℝ}
    (hk1 : 1<k) (hk2 : k<2) (hR : 0<R) (hh : 0≤h) :
    let Q := (fullTape k R).map shellPointProcess
    ∃ L : Measure ℝ → ℝ, Measurable L ∧
      IsProbabilityMeasure (RareGridComparison.reweight Q L) ∧
      (∀ (f : ℝ → ℝ), Measurable f → (∀ x, 0 ≤ f x) → ∀ n : ℕ,
        (∀ x ≤ delta n, f x = 0) →
        (∫ m, observedLaplace f m ∂RareGridComparison.reweight Q L) =
          Real.exp (∫ x, (Real.exp (-f x)-1) ∂(RarePoissonIntensity.intensity k R).withDensity
            (fun x => ENNReal.ofReal (1+h*x)))) ∧
      (InformationTheory.klDiv Q (RareGridComparison.reweight Q L)).toReal =
        Real.pi*R*h^k/(k*|Real.sin (Real.pi*k)|) := by
  obtain ⟨g,mg,ig,g1,lg,_⟩ := common_heavy_from_finite hk1 hk2 hR hh
    (fun a ha n => physical_cutoff_law hk1 hk2 hR ha.1 n)
    (fun _ a ha t n => physical_grid_cutoff hk1 hk2 hR a (fun j => (ha j).1) t n)
  obtain ⟨L,mL,_,eL⟩ := point_factors_infinite hk1 hk2 hR g ig lg
  have hH : h ∈ Icc 0 h := ⟨hh,le_rfl⟩
  obtain ⟨hP,hK⟩ := physical_poisson_kl_of_density hk1 hk2 hR hh (g h) (ig h hH)
      (g1 h hH) (lg h hH) (L h) (mL h hH) (eL h hH)
  dsimp only at hP hK ⊢
  refine ⟨L h,mL h hH,hP,?_,hK.trans (poisson_jump_integral_closed hk1 hk2 hR hh)⟩
  have hMap : RareGridComparison.reweight ((fullTape k R).map shellPointProcess) (L h) =
      (RareGridComparison.reweight (fullTape k R) (fun w => Real.exp (g h w))).map shellPointProcess := by
    unfold RareGridComparison.reweight
    rw [← RareDensityLift.map_density_comp ⟨measurable_shellPointProcess,rfl⟩ _ (mL h hH).ennreal_ofReal]
    exact congrArg (Measure.map shellPointProcess)
      (withDensity_congr_ae ((eL h hH).symm.fun_comp ENNReal.ofReal))
  intro f hf hf0 n hz
  rw [hMap]
  exact observed_point_process_tilt_window hk1 hk2 hR hh f hf hf0 n hz _ (mg h hH).exp
    (fun _ => Real.exp_nonneg _) (ig h hH) (lg h hH)

end
end RareLimitEntropyJoin
