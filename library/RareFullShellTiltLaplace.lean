module

public import RareShellLaplace
public import RareCutoffPointTilt
public import RareActualShellCutoff
public import RarePoissonPointSufficiency

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace RareCutoffCompound
noncomputable section
theorem shell_tilt_laplace (ν : Measure ℝ) [IsFiniteMeasure ν] (hn : ν univ ≠ 0)
    (hpos : ∀ᵐ x ∂ν, 0 < x) {h : ℝ} (hh : 0 ≤ h)
    (hxI : Integrable (fun x : ℝ => h*x) ν)
    (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    let νh := ν.withDensity (fun x => ENNReal.ofReal (1+h*x))
    (∫ w : CountMarks ℝ, Real.exp ((∑ i : Fin w.1, Real.log (1+h*w.2 i)) -
      (∫ x, h*x ∂ν) - (∫ x, f x ∂pointMeasure w))
      ∂tapeLaw (ν.real univ) (normalization ν)) =
      Real.exp (∫ x, (Real.exp (-f x) - 1) ∂νh) := by
  let νh := ν.withDensity (fun x => ENNReal.ofReal (1+h*x))
  let g := fun x : ℝ => Real.log (1+h*x) - f x
  let b := ∫ x, h*x ∂ν
  have hm : Measurable g := ((Real.measurable_log.comp
    ((measurable_const.mul measurable_id).const_add 1))).sub hf
  have hA : Integrable (fun x : ℝ => 1+h*x) ν := (integrable_const 1).add hxI
  have heq : (fun x => Real.exp (g x)) =ᵐ[ν]
      fun x => (1+h*x)*Real.exp (-f x) := by
    filter_upwards [hpos] with x hx
    have hx' : 0 < 1+h*x := by positivity
    simp [g,sub_eq_add_neg,Real.exp_add, Real.exp_log hx']
  have hG : Integrable (fun x => Real.exp (g x)) ν := by
    refine hA.mono' hm.exp.aestronglyMeasurable ?_
    filter_upwards [hpos,heq] with x hx he
    rw [he,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x)))
  have ht (w : CountMarks ℝ) :
      Real.exp ((∑ i : Fin w.1, Real.log (1+h*w.2 i)) - b -
        (∫ x, f x ∂pointMeasure w)) =
      Real.exp (-b) * Real.exp (∑ i : Fin w.1, g (w.2 i)) := by
    rw [pointMeasure_integral _ f hf, ← Real.exp_add]
    congr 1
    simp only [g,Finset.sum_sub_distrib]
    ring
  change (∫ w : CountMarks ℝ, Real.exp ((∑ i : Fin w.1, Real.log (1+h*w.2 i)) - b -
        (∫ x, f x ∂pointMeasure w)) ∂tapeLaw (ν.real univ) (normalization ν)) =
    Real.exp (∫ x, (Real.exp (-f x)-1) ∂νh)
  simp_rw [ht]
  rw [integral_const_mul,normalized_exponential_tape ν hn g hm hG,← Real.exp_add]
  congr 1
  unfold νh
  have mW : Measurable (fun x : ℝ => ENNReal.ofReal (1+h*x)) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul mW (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [show -b + (∫ x, (Real.exp (g x) - 1) ∂ν) =
      ∫ x, (Real.exp (g x) - 1) - h*x ∂ν by
        rw [show (∫ x, Real.exp (g x) - 1 - h*x ∂ν) =
          (∫ x, Real.exp (g x) - 1 ∂ν) - (∫ x, h*x ∂ν) from
            integral_sub (hG.sub (integrable_const 1)) hxI]
        unfold b
        ring]
  apply integral_congr_ae
  filter_upwards [hpos,heq] with x hx he
  rw [he, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

def tiltedLaplaceKernel (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1+h*x)*(Real.exp (-f x)-1)

-- Bounded budget for joining the physical finite cutoff with independent marks.
set_option maxHeartbeats 650000 in
theorem shell_partial_tilt_laplace {κ R h : ℝ} (hk : 1 < κ) (hk2 : κ < 2) (hR : 0 < R)
    (hh : 0 ≤ h) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (n : ℕ) :
    (∫ w, Real.exp (shellCutoff κ R h (n+1) w) * partialLaplace f (n+1) w ∂fullTape κ R) =
      Real.exp (∫ x, tiltedLaplaceKernel h f x ∂levyCut κ R (delta n)) := by
  let P := fullTape κ R
  let S := shellSeq κ R
  let F (i : ℕ) (w : CountMarks ℝ) :=
    Real.exp (jumpObserve (S i) (fun x => Real.log (1+h*x)) h w - markTotal f w)
  have hk0 : 0 < κ := by linarith
  let : ∀ i, IsProbabilityMeasure (shellTape κ R i) := fun i => shellTape_prob hk0 hR i
  have ms (i : ℕ) : Measurable (F i) := by
    unfold F jumpObserve tapeObserve
    exact ((sum_marks_measurable _ (fun x : ℝ => Real.log (1+h*x))
      ((measurable_const.add (measurable_const.mul measurable_id)).log)).sub
      (measurable_markTotal f hf)).exp
  have hI : iIndepFun (fun i (w : ℕ → CountMarks ℝ) => F i (w i)) P :=
    iIndepFun_infinitePi ms
  have hFin : iIndepFun (fun (i : Fin (n+1)) (w : ℕ → CountMarks ℝ) => F i (w i)) P :=
    hI.precomp Fin.val_injective
  have expos (i : ℕ) : ∀ᵐ x ∂S i, 0 < x := by
    have hle : S i ≤ RarePoissonIntensity.intensity κ R := by
      rw [← shellSeq_sum_measure κ R]
      exact Measure.le_sum _ i
    exact (ae_mono hle) ((withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (μ := volume) measurableSet_Ioi))
  have eq1 (w : ℕ → CountMarks ℝ) :
      Real.exp (shellCutoff κ R h (n+1) w) * partialLaplace f (n+1) w =
        ∏ i : Fin (n+1), F i (w i) := by
    unfold shellCutoff partialLaplace F
    rw [physical_cutoff_eq_partial hk hk2 hR hh n,← Real.exp_add,← Real.exp_sum,
      Fin.sum_univ_eq_sum_range
        (fun i => jumpObserve (S i) (fun x => Real.log (1+h*x)) h (w i) - markTotal f (w i)) (n+1),
      Finset.sum_sub_distrib]
    rfl
  have eq2 (i : ℕ) :
      (∫ w, F i (w i) ∂P) = Real.exp (∫ x, tiltedLaplaceKernel h f x ∂S i) := by
    have := shellSeq_finite hk0 hR.le i
    have hm := measurePreserving_eval_infinitePi (shellTape κ R) i
    change (∫ w, F i (w i) ∂Measure.infinitePi (shellTape κ R)) = _
    have hmap := integral_map (μ := Measure.infinitePi (shellTape κ R))
      (φ := fun w : ℕ → CountMarks ℝ => w i) hm.measurable.aemeasurable (ms i).aestronglyMeasurable
    rw [hm.map_eq] at hmap
    rw [← hmap]
    have hi : Integrable (fun x : ℝ => h*x) (S i) := (shell_linear_integrable hk i).const_mul h
    have Q := shell_tilt_laplace (S i) (shellSeq_nonzero hk0 hR i) (expos i) hh hi f hf hf0
    dsimp only at Q
    simp_rw [pointMeasure_integral _ f hf] at Q
    have e (w : CountMarks ℝ) :
        F i w = Real.exp ((∑ j : Fin w.1, Real.log (1+h*w.2 j)) -
          (∫ x, h*x ∂S i) - ∑ j : Fin w.1, f (w.2 j)) := by
      unfold F jumpObserve tapeObserve markTotal
      congr 1
      ring
    simp_rw [e]
    rw [show shellTape κ R i = tapeLaw ((S i).real univ) (normalization (S i)) from rfl, Q]
    congr 1
    have mW : Measurable (fun x : ℝ => ENNReal.ofReal (1+h*x)) := by fun_prop
    rw [integral_withDensity_eq_integral_toReal_smul mW (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [expos i] with x hx
    rw [ENNReal.toReal_ofReal (by positivity)]
    rfl
  simp_rw [eq1]
  rw [hFin.integral_fun_prod_eq_prod_integral (fun i =>
    ((ms i).comp (measurable_pi_apply (i:ℕ))).aestronglyMeasurable)]
  simp_rw [eq2]
  rw [← Real.exp_sum,Fin.sum_univ_eq_sum_range
    (fun i => ∫ x, tiltedLaplaceKernel h f x ∂S i) (n+1),← integral_finsetSum_measure]
  · rw [shellSeq_sum]
  · intro i hi
    have := shellSeq_finite hk0 hR.le i
    apply ((integrable_const (1:ℝ)).add ((shell_linear_integrable hk i).const_mul h)).mono'
    · exact ((measurable_const.add (measurable_const.mul measurable_id)).mul
        (hf.neg.exp.sub measurable_const)).aestronglyMeasurable
    · filter_upwards [expos i] with x hx
      unfold tiltedLaplaceKernel
      have hE : Real.exp (-f x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x))
      have hA : 0 ≤ 1+h*x := by positivity
      rw [norm_mul,Real.norm_of_nonneg hA,Real.norm_of_nonpos (sub_nonpos.mpr hE)]
      exact mul_le_of_le_one_right hA (by linarith [Real.exp_pos (-f x)])

theorem cutoff_laplace_weight_pass {κ R h : ℝ} (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (W : (ℕ → CountMarks ℝ) → ℝ) (iW : Integrable W (fullTape κ R))
    (iL : ∀ n, Integrable (fun w => Real.exp (shellCutoff κ R h n w)) (fullTape κ R))
    (hL : Tendsto (fun n => ∫ w, |Real.exp (shellCutoff κ R h n w)-W w| ∂fullTape κ R)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, Real.exp (shellCutoff κ R h n w)*partialLaplace f n w ∂fullTape κ R)
      atTop (𝓝 (∫ w, W w*fullLaplace f w ∂fullTape κ R)) := by
  let P := fullTape κ R
  let p := partialLaplace f
  let L (n : ℕ) (w : ℕ → CountMarks ℝ) := Real.exp (shellCutoff κ R h n w)
  have hLp (n : ℕ) : Integrable (fun w => L n w*p n w) P := by
    refine (iL n).norm.mono' ((shellCutoff_measurable κ R h n).exp.aestronglyMeasurable.mul
      (measurable_partialLaplace f hf n).aestronglyMeasurable) (ae_of_all _ fun w => ?_)
    rw [norm_mul, Real.norm_of_nonneg (partialLaplace_bound f hf0 n w).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (partialLaplace_bound f hf0 n w).2
  have hWp (n : ℕ) : Integrable (fun w => W w*p n w) P := by
    refine iW.norm.mono' (iW.aestronglyMeasurable.mul
      (measurable_partialLaplace f hf n).aestronglyMeasurable) (ae_of_all _ fun w => ?_)
    rw [norm_mul, Real.norm_of_nonneg (partialLaplace_bound f hf0 n w).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (partialLaplace_bound f hf0 n w).2
  have hpt (w : ℕ → CountMarks ℝ) :
      Tendsto (fun n => p n w) atTop (𝓝 (fullLaplace f w)) := by
    apply tendsto_atTop_ciInf (partialLaplace_anti f hf0 w)
    exact ⟨0,by rintro _ ⟨n,rfl⟩; exact (partialLaplace_bound f hf0 n w).1⟩
  have hmain := tendsto_integral_filter_of_dominated_convergence (μ := P)
    (fun w => ‖W w‖) (Eventually.of_forall fun n => (hWp n).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun w => by
      rw [norm_mul,Real.norm_of_nonneg (partialLaplace_bound f hf0 n w).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (partialLaplace_bound f hf0 n w).2)
    iW.norm (ae_of_all _ fun w => (hpt w).const_mul (W w))
  have hd (n : ℕ) :
      |(∫ w, L n w*p n w ∂P) - (∫ w, W w*p n w ∂P)| ≤ ∫ w, |L n w-W w| ∂P := by
    rw [← integral_sub (hLp n) (hWp n),← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ((iL n).sub iW).norm
    exact ae_of_all _ fun w => by
      rw [← sub_mul,norm_mul,Real.norm_of_nonneg (partialLaplace_bound f hf0 n w).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (partialLaplace_bound f hf0 n w).2
  have hzero : Tendsto (fun n => (∫ w, L n w*p n w ∂P) - (∫ w, W w*p n w ∂P)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using hd n) hL
  convert hzero.add hmain using 1
  · funext n
    dsimp only [P,L,p]
    ring
  · rw [zero_add]


theorem tilted_cutoff_exponent_limit {κ R h : ℝ} (f : ℝ → ℝ)
    (hI : Integrable (tiltedLaplaceKernel h f) (RarePoissonIntensity.intensity κ R)) :
    Tendsto (fun δ => ∫ x, tiltedLaplaceKernel h f x ∂levyCut κ R δ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, tiltedLaplaceKernel h f x ∂RarePoissonIntensity.intensity κ R)) := by
  let ν := RarePoissonIntensity.intensity κ R
  let J := tiltedLaplaceKernel h f
  have hp : ∀ᵐ x ∂ν, 0 < x := (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (μ := volume) measurableSet_Ioi)
  simp only [levyCut, ← integral_indicator measurableSet_Ioi]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖J x‖)
    (Eventually.of_forall fun δ => hI.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun δ => ae_of_all _ fun x => ?_) hI.norm ?_
  · by_cases hx : x ∈ Ioi δ
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,norm_zero]
      exact norm_nonneg _
  · filter_upwards [hp] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_lt_nhds hx).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with δ hδ
    exact (indicator_of_mem (show x ∈ Ioi δ from hδ) J).symm

theorem full_shell_tilt_laplace {κ R h : ℝ} (hk : 1 < κ) (hk2 : κ < 2) (hR : 0 < R)
    (hh : 0 ≤ h) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hI : Integrable (tiltedLaplaceKernel h f) (RarePoissonIntensity.intensity κ R))
    (W : (ℕ → CountMarks ℝ) → ℝ) (iW : Integrable W (fullTape κ R))
    (iL : ∀ n, Integrable (fun w => Real.exp (shellCutoff κ R h n w)) (fullTape κ R))
    (hL : Tendsto (fun n => ∫ w, |Real.exp (shellCutoff κ R h n w)-W w| ∂fullTape κ R)
      atTop (𝓝 0)) :
    (∫ w, W w*fullLaplace f w ∂fullTape κ R) =
      Real.exp (∫ x, (Real.exp (-f x)-1) ∂(RarePoissonIntensity.intensity κ R).withDensity
        (fun x => ENNReal.ofReal (1+h*x))) := by
  let ν := RarePoissonIntensity.intensity κ R
  have mW : Measurable (fun x : ℝ => ENNReal.ofReal (1+h*x)) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul mW (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have ee : (∫ x, (ENNReal.ofReal (1+h*x)).toReal • (Real.exp (-f x)-1) ∂ν) =
        (∫ x, tiltedLaplaceKernel h f x ∂ν) := by
    apply integral_congr_ae
    have hp : ∀ᵐ x ∂ν, 0 < x := (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (μ := volume) measurableSet_Ioi)
    filter_upwards [hp] with x hx
    rw [ENNReal.toReal_ofReal (by positivity)]
    rfl
  change _ = Real.exp (∫ x, (ENNReal.ofReal (1+h*x)).toReal • (Real.exp (-f x)-1) ∂ν)
  rw [ee]
  have A := (cutoff_laplace_weight_pass f hf hf0 W iW iL hL).comp (tendsto_add_atTop_nat 1)
  have C := (Real.continuous_exp.tendsto _).comp ((tilted_cutoff_exponent_limit f hI).comp delta_tendsto)
  exact tendsto_nhds_unique A (C.congr (fun n => (shell_partial_tilt_laplace hk hk2 hR hh f hf hf0 n).symm))

def observedLaplace (f : ℝ → ℝ) (m : Measure ℝ) : ℝ :=
  Real.exp (-(∫⁻ x, ENNReal.ofReal (f x) ∂m).toReal)

theorem observedLaplace_measurable (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (observedLaplace f) :=
  (Measure.measurable_lintegral hf.ennreal_ofReal).ennreal_toReal.neg.exp

/-- Tests vanishing at and below a positive cutoff are read directly from
the physical counting measure, with no labels retained. -/
theorem point_observed_laplace {κ R : ℝ} (hk : 0 < κ) (hR : 0 < R)
    (f : ℝ → ℝ) (hf0 : ∀ x, 0 ≤ f x) (k : ℕ) (hzero : ∀ x ≤ delta k, f x = 0) :
    fullLaplace f =ᵐ[fullTape κ R] observedLaplace f ∘ shellPointProcess := by
  filter_upwards [fullTape_support hk hR] with w hw
  let F (i : ℕ) := markTotal f (w i)
  have hz (i : ℕ) (hi : k < i) : F i = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact hzero _ (shell_below_cutoff hi (hw i j))
  have hs (n : ℕ) (hn : k+1 ≤ n) :
      (∑ i ∈ Finset.range n, F i) = ∑ i ∈ Finset.range (k+1), F i := by
    symm
    apply Finset.sum_subset (Finset.range_mono hn)
    intro i _ hi
    exact hz i (by
      have hki : ¬ i < k+1 := fun ht => hi (Finset.mem_range.mpr ht)
      omega)
  have hp : Tendsto (fun n => partialLaplace f n w) atTop (𝓝 (fullLaplace f w)) := by
    apply tendsto_atTop_ciInf (partialLaplace_anti f hf0 w)
    exact ⟨0, by rintro _ ⟨n,rfl⟩; exact (partialLaplace_bound f hf0 n w).1⟩
  have hp' : Tendsto (fun n => partialLaplace f n w) atTop
      (𝓝 (Real.exp (-∑ i ∈ Finset.range (k+1), F i))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    unfold partialLaplace
    rw [hs n hn]
  have hnF (i : ℕ) : 0 ≤ F i := Finset.sum_nonneg (fun j _ => hf0 ((w i).2 j))
  have hmark (i : ℕ) :
      (∫⁻ x, ENNReal.ofReal (f x) ∂pointMeasure (w i)) = ENNReal.ofReal (F i) := by
    unfold pointMeasure
    rw [lintegral_finsetSum_measure]
    simp_rw [lintegral_dirac]
    exact (ENNReal.ofReal_sum_of_nonneg (fun j _ => hf0 ((w i).2 j))).symm
  have e : (∫⁻ x, ENNReal.ofReal (f x) ∂shellPointProcess w).toReal =
      ∑ i ∈ Finset.range (k+1), F i := by
    rw [shellPointProcess_lintegral]
    simp_rw [hmark]
    rw [tsum_eq_sum (s := Finset.range (k+1)) (fun i hi => by
      rw [hz i (by
        have hki : ¬ i < k+1 := fun ht => hi (Finset.mem_range.mpr ht)
        omega), ENNReal.ofReal_zero]),
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnF i),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hnF i)]
  rw [tendsto_nhds_unique hp hp']
  change _ = Real.exp (-(∫⁻ x, ENNReal.ofReal (f x) ∂shellPointProcess w).toReal)
  rw [e]

theorem physical_cutoff_likelihood_integrable {κ R h : ℝ}
    (hk : 1 < κ) (hk2 : κ < 2) (hR : 0 < R) (hh : 0 ≤ h) (n : ℕ) :
    Integrable (fun w => Real.exp (shellCutoff κ R h n w)) (fullTape κ R) := by
  have := fullTape_probability (zero_lt_one.trans hk) hR
  cases n with
  | zero => simp
  | succ n =>
    have m := shellCutoff_measurable κ R h (n+1)
    refine ⟨m.exp.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le),
      ← lintegral_map Real.measurable_exp.ennreal_ofReal m]
    change (∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(fullTape κ R).map (shellCutoff κ R h (n+1))) < ⊤
    rw [show (fullTape κ R).map (shellCutoff κ R h (n+1)) = levyLogLaw κ R h (delta n) from
        physical_cutoff_law hk hk2 hR hh n,
      cutoff_likelihood_mean_one hk hR (delta_pos n) hh]
    exact ENNReal.one_lt_top

theorem full_point_tilt_laplace {κ R h : ℝ} (hk : 1 < κ) (hk2 : κ < 2) (hR : 0 < R)
    (hh : 0 ≤ h) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hI : Integrable (tiltedLaplaceKernel h f) (RarePoissonIntensity.intensity κ R))
    (k : ℕ) (hzero : ∀ x ≤ delta k, f x = 0)
    (W : (ℕ → CountMarks ℝ) → ℝ) (iW : Integrable W (fullTape κ R))
    (hL : Tendsto (fun n => ∫ w, |Real.exp (shellCutoff κ R h n w)-W w| ∂fullTape κ R)
      atTop (𝓝 0)) :
    (∫ w, W w*observedLaplace f (shellPointProcess w) ∂fullTape κ R) =
      Real.exp (∫ x, (Real.exp (-f x)-1) ∂(RarePoissonIntensity.intensity κ R).withDensity
        (fun x => ENNReal.ofReal (1+h*x))) := by
  rw [← full_shell_tilt_laplace hk hk2 hR hh f hf hf0 hI W iW
    (physical_cutoff_likelihood_integrable hk hk2 hR hh) hL]
  apply integral_congr_ae
  filter_upwards [point_observed_laplace (zero_lt_one.trans hk) hR f hf0 k hzero] with w hw
  change fullLaplace f w = observedLaplace f (shellPointProcess w) at hw
  rw [hw]

theorem tilted_kernel_integrable_on_window {κ R h : ℝ} (hk : 1 < κ) (hR : 0 < R)
    (hh : 0 ≤ h) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (k : ℕ) (hzero : ∀ x ≤ delta k, f x = 0) :
    Integrable (tiltedLaplaceKernel h f) (RarePoissonIntensity.intensity κ R) := by
  let ν := RarePoissonIntensity.intensity κ R
  let J := tiltedLaplaceKernel h f
  have := levyCut_finite (zero_lt_one.trans hk) hR.le (delta_pos k)
  have hm : Measurable J := ((measurable_const.add (measurable_const.mul measurable_id)).mul
    (hf.neg.exp.sub measurable_const))
  have hx : Integrable (fun x => 1+h*x) (levyCut κ R (delta k)) :=
    (integrable_const (1:ℝ)).add ((cutoff_linear_integrable (R := R) hk (delta_pos k)).const_mul h)
  have hJ : Integrable J (levyCut κ R (delta k)) := by
    refine hx.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := ν) (s := Ioi (delta k)) measurableSet_Ioi] with x hx
    have hp : 0 < x := (delta_pos k).trans hx
    unfold J tiltedLaplaceKernel
    have he : Real.exp (-f x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x))
    have hA : 0 ≤ 1+h*x := by positivity
    rw [norm_mul,Real.norm_of_nonneg hA,Real.norm_of_nonpos (sub_nonpos.mpr he)]
    exact mul_le_of_le_one_right hA (by linarith [Real.exp_pos (-f x)])
  refine ((integrable_indicator_iff measurableSet_Ioi).2 hJ).congr (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Ioi (delta k)
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    simp [tiltedLaplaceKernel,hzero x (not_lt.mp hx)]

theorem full_point_tilt_window {κ R h : ℝ} (hk : 1 < κ) (hk2 : κ < 2) (hR : 0 < R)
    (hh : 0 ≤ h) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (k : ℕ) (hzero : ∀ x ≤ delta k, f x = 0)
    (W : (ℕ → CountMarks ℝ) → ℝ) (iW : Integrable W (fullTape κ R))
    (hL : Tendsto (fun n => ∫ w, |Real.exp (shellCutoff κ R h n w)-W w| ∂fullTape κ R)
      atTop (𝓝 0)) :
    (∫ w, W w*observedLaplace f (shellPointProcess w) ∂fullTape κ R) =
      Real.exp (∫ x, (Real.exp (-f x)-1) ∂(RarePoissonIntensity.intensity κ R).withDensity
        (fun x => ENNReal.ofReal (1+h*x))) :=
  full_point_tilt_laplace hk hk2 hR hh f hf hf0
    (tilted_kernel_integrable_on_window hk hR hh f hf hf0 k hzero) k hzero W iW hL

theorem observed_point_process_tilt_window {κ R h : ℝ} (hk : 1 < κ) (hk2 : κ < 2)
    (hR : 0 < R) (hh : 0 ≤ h) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (k : ℕ) (hzero : ∀ x ≤ delta k, f x = 0)
    (W : (ℕ → CountMarks ℝ) → ℝ) (mW : Measurable W) (nW : ∀ w, 0 ≤ W w)
    (iW : Integrable W (fullTape κ R))
    (hL : Tendsto (fun n => ∫ w, |Real.exp (shellCutoff κ R h n w)-W w| ∂fullTape κ R)
      atTop (𝓝 0)) :
    (∫ m, observedLaplace f m ∂(RareGridComparison.reweight (fullTape κ R) W).map
      shellPointProcess) =
      Real.exp (∫ x, (Real.exp (-f x)-1) ∂(RarePoissonIntensity.intensity κ R).withDensity
        (fun x => ENNReal.ofReal (1+h*x))) := by
  rw [integral_map measurable_shellPointProcess.aemeasurable
    (observedLaplace_measurable f hf).aestronglyMeasurable]
  unfold RareGridComparison.reweight
  rw [integral_withDensity_eq_integral_toReal_smul mW.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (nW _), smul_eq_mul]
  exact full_point_tilt_window hk hk2 hR hh f hf hf0 k hzero W iW hL

end
end RareCutoffCompound
