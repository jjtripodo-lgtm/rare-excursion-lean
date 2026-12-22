module

public import ExcursionJointStationarity
public import ExcursionPerturbation

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace ExcursionIntegratedPerturbation
open ExcursionStationaryApproximation ExcursionPerturbation

theorem integrated_absorption {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y U : Ω → ℝ) {t p : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (mA : Measurable A) (mY : Measurable Y) (mU : Measurable U)
    (hA : ∀ᵐ x ∂μ, 0 ≤ A x) (hY : ∀ᵐ x ∂μ, 0 ≤ Y x) (hU : ∀ᵐ x ∂μ, 0 ≤ U x)
    (hInd : IndepFun A (fun x => (Y x,U x)) μ)
    (hStat : Measure.map (fun x => (step t (A x) (Y x), affine t (A x) (U x))) μ =
      Measure.map (fun x => (Y x,U x)) μ)
    (iA : Integrable (fun x => (A x)^p) μ)
    (iD : Integrable (fun x => |Y x-U x|^p) μ)
    (iE : Integrable (fun x => ((t+U x)*min (U x) 1)^p) μ)
    (hm : (∫ x, (A x)^p ∂μ) < 1) :
    (∫ x, |Y x-U x|^p ∂μ) ≤
      ((∫ x, (A x)^p ∂μ)/(1-(∫ x, (A x)^p ∂μ))) * ∫ x, ((t+U x)*min (U x) 1)^p ∂μ := by
  let a (x : Ω) := (A x)^p
  let d (x : Ω) := |Y x-U x|^p
  let e (x : Ω) := ((t+U x)*min (U x) 1)^p
  let V (x : Ω) := (step t (A x) (Y x), affine t (A x) (U x))
  let dist (z : ℝ × ℝ) := |z.1-z.2|^p
  let err (z : ℝ × ℝ) := ((t+z.2)*min z.2 1)^p
  have hma : Measurable (fun z : ℝ => z^p) := (Real.continuous_rpow_const hp).measurable
  have hmd : Measurable dist := hma.comp (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
  have hme : Measurable err := hma.comp ((measurable_const.add measurable_snd).mul
    (measurable_snd.min measurable_const))
  have hmv : Measurable V :=
    ((mA.mul (measurable_const.add mY)).div (measurable_const.add mY)).prodMk
      (mA.mul (measurable_const.add mU))
  have hdu : (∫ x, dist (V x) ∂μ) = ∫ x, d x ∂μ := by
    rw [← integral_map hmv.aemeasurable hmd.aestronglyMeasurable, hStat,
      integral_map (mY.prodMk mU).aemeasurable hmd.aestronglyMeasurable]
  have hdind : IndepFun a d μ := hInd.comp hma hmd
  have heind : IndepFun a e μ := hInd.comp hma hme
  have iad : Integrable (fun x => a x * d x) μ := hdind.integrable_mul iA iD
  have iae : Integrable (fun x => a x * e x) μ := heind.integrable_mul iA iE
  have hdom : ∀ᵐ x ∂μ, dist (V x) ≤ a x*d x + a x*e x := by
    filter_upwards [hA,hY,hU] with x hAx hYx hUx
    exact perturbed_synchronous_rpow ht hAx hYx hUx hp hp1
  have h := integral_mono_of_nonneg (ae_of_all μ (fun x => Real.rpow_nonneg (abs_nonneg _) p))
    (iad.add iae) hdom
  rw [hdu] at h
  change (∫ x, d x ∂μ) ≤ ∫ x, a x*d x+a x*e x ∂μ at h
  rw [integral_add iad iae,
    hdind.integral_fun_mul_eq_mul_integral iA.aestronglyMeasurable iD.aestronglyMeasurable,
    heind.integral_fun_mul_eq_mul_integral iA.aestronglyMeasurable iE.aestronglyMeasurable] at h
  rw [mul_comm (∫ x, a x ∂μ) (∫ x, d x ∂μ),
    mul_comm (∫ x, a x ∂μ) (∫ x, e x ∂μ)] at h
  exact stationary_coupling_absorb hm h


open ExcursionJointStationarity ExcursionNonlinearStationary ExcursionPerpetuityAtRoot

theorem actual_uniform_absorption {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i))
    (ha : ∀ i x, 0 ≤ A i x) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {κ p : ℝ} (hk : 0 < κ) (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (iA : Integrable (fun x => (A 0 x)^p) μ) (hm : (∫ x, (A 0 x)^p ∂μ) < 1)
    (K : ℝ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    let Y : Ω → ℝ := fun x => limit t (fun i => A (i+1) x)
    let U : Ω → ℝ := fun x => t * (perpetuity (fun i => A (i+1)) x - 1)
    (∀ᵐ x ∂μ, Y x ≤ U x) →
    Integrable (fun x => (U x)^p) μ →
    Integrable (fun x => ((t+U x)*min (U x) 1)^p) μ →
    (∫ x, ((t+U x)*min (U x) 1)^p ∂μ) ≤ K*t^κ →
    (∫ x, |Y x-U x|^p ∂μ) ≤
      (((∫ x, (A 0 x)^p ∂μ)/(1-(∫ x, (A 0 x)^p ∂μ)))*K)*t^κ := by
  dsimp only
  let Y : Ω → ℝ := fun x => limit t (fun i => A (i+1) x)
  let U : Ω → ℝ := fun x => t * (perpetuity (fun i => A (i+1)) x - 1)
  intro hYU iU iE hE
  have hY : ∀ x, 0 ≤ Y x := fun x => limit_nonneg ht _ (fun i => ha (i+1) x)
  have hU : ∀ᵐ x ∂μ, 0 ≤ U x := hYU.mono (fun x hx => (hY x).trans hx)
  have mY : Measurable Y := limit_measurable ht _ (fun i => hA (i+1)) (fun i x => ha (i+1) x)
  have mU : Measurable U := measurable_const.mul
    ((ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval (fun i => hA (i+1)))).sub measurable_const)
  have iD : Integrable (fun x => |Y x-U x|^p) μ := by
    apply iU.mono' (((Real.continuous_rpow_const hp).measurable.comp
      (continuous_abs.measurable.comp (mY.sub mU))).aestronglyMeasurable)
    filter_upwards [hYU] with x hx
    change ‖|Y x-U x|^p‖ ≤ (U x)^p
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonpos (sub_nonpos.mpr hx), neg_sub]
    exact Real.rpow_le_rpow (sub_nonneg.mpr hx) (by linarith [hY x]) hp
  have stat := actual_joint_stationary μ t ht A hA ha hi hd hnot hk hki hroot
  have h := integrated_absorption μ (A 0) Y U ht hp hp1 (hA 0) mY mU
    (.of_forall (ha 0)) (.of_forall hY) hU stat.1 stat.2 iA iD iE hm
  have hC : 0 ≤ (∫ x, (A 0 x)^p ∂μ)/(1-(∫ x, (A 0 x)^p ∂μ)) :=
    div_nonneg (integral_nonneg (fun x => Real.rpow_nonneg (ha 0 x) _)) (by linarith)
  exact h.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hE hC)


noncomputable def coef (p q : ℝ) := q*(1/q)^p

theorem weighted_rpow {d e p q : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hp : 1 ≤ p) (hq : 0 < q) (hq1 : q < 1) :
    (d+e)^p ≤ coef p q*d^p + coef p (1-q)*e^p := by
  have hq' : 0 < 1-q := by linarith
  let x := (1/q)*d
  let y := (1/(1-q))*e
  have hx : 0 ≤ x := mul_nonneg (by positivity) hd
  have hy : 0 ≤ y := mul_nonneg (by positivity) he
  have h := (convexOn_rpow hp).2 (show x ∈ Ici (0:ℝ) from hx) (show y ∈ Ici (0:ℝ) from hy)
    hq.le hq'.le (show q+(1-q)=1 by ring)
  simp only [smul_eq_mul] at h
  have hxy : q*x+(1-q)*y = d+e := by
    dsimp [x,y]
    field_simp [hq.ne',hq'.ne']
  rw [hxy] at h
  dsimp [x,y] at h
  rw [Real.mul_rpow (by positivity) hd, Real.mul_rpow (by positivity) he] at h
  simpa only [coef,mul_assoc] using h

theorem exists_absorption_weight {p m : ℝ} (hp : 0 ≤ p) (hm : m < 1) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ m*coef p q < 1 := by
  have hc : ContinuousAt (fun q : ℝ => m*coef p q) 1 := by
    unfold coef
    exact continuousAt_const.mul (continuousAt_id.mul
      ((Real.continuous_rpow_const hp).continuousAt.comp
        (continuousAt_const.div continuousAt_id one_ne_zero)))
  have hne : ∀ᶠ q : ℝ in 𝓝 1, m*coef p q < 1 :=
    (hc.eventually (gt_mem_nhds (show m*coef p 1 < 1 by simpa [coef] using hm)))
  rcases Metric.mem_nhds_iff.mp hne with ⟨ε,hε,hs⟩
  let δ := min (ε/2) (1/2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδe : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ1 : δ ≤ 1/2 := min_le_right _ _
  refine ⟨1-δ, by linarith, by linarith, hs ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  rw [show 1-δ-1 = -δ by ring, abs_neg, abs_of_pos hδ]
  exact hδe

theorem integrated_absorption_large {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y U : Ω → ℝ) {t p : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hp : 1 ≤ p) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (mA : Measurable A) (mY : Measurable Y) (mU : Measurable U)
    (hA : ∀ᵐ x ∂μ, 0 ≤ A x) (hY : ∀ᵐ x ∂μ, 0 ≤ Y x) (hU : ∀ᵐ x ∂μ, 0 ≤ U x)
    (hInd : IndepFun A (fun x => (Y x,U x)) μ)
    (hStat : Measure.map (fun x => (step t (A x) (Y x), affine t (A x) (U x))) μ =
      Measure.map (fun x => (Y x,U x)) μ)
    (iA : Integrable (fun x => (A x)^p) μ)
    (iD : Integrable (fun x => |Y x-U x|^p) μ)
    (iE : Integrable (fun x => ((t+U x)*min (U x) 1)^p) μ)
    (hm : (∫ x, (A x)^p ∂μ)*coef p q < 1) :
    (∫ x, |Y x-U x|^p ∂μ) ≤
      (((∫ x, (A x)^p ∂μ)*coef p (1-q))/(1-(∫ x, (A x)^p ∂μ)*coef p q)) * ∫ x, ((t+U x)*min (U x) 1)^p ∂μ := by
  let a (x : Ω) := (A x)^p
  let d (x : Ω) := |Y x-U x|^p
  let e (x : Ω) := ((t+U x)*min (U x) 1)^p
  let V (x : Ω) := (step t (A x) (Y x), affine t (A x) (U x))
  let dist (z : ℝ × ℝ) := |z.1-z.2|^p
  let err (z : ℝ × ℝ) := ((t+z.2)*min z.2 1)^p
  have hp0 : 0 ≤ p := by linarith
  have hma : Measurable (fun z : ℝ => z^p) := (Real.continuous_rpow_const hp0).measurable
  have hmd : Measurable dist := hma.comp (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
  have hme : Measurable err := hma.comp ((measurable_const.add measurable_snd).mul
    (measurable_snd.min measurable_const))
  have hmv : Measurable V :=
    ((mA.mul (measurable_const.add mY)).div (measurable_const.add mY)).prodMk
      (mA.mul (measurable_const.add mU))
  have hdu : (∫ x, dist (V x) ∂μ) = ∫ x, d x ∂μ := by
    rw [← integral_map hmv.aemeasurable hmd.aestronglyMeasurable, hStat,
      integral_map (mY.prodMk mU).aemeasurable hmd.aestronglyMeasurable]
  have hdind : IndepFun a d μ := hInd.comp hma hmd
  have heind : IndepFun a e μ := hInd.comp hma hme
  have iad : Integrable (fun x => a x * d x) μ := hdind.integrable_mul iA iD
  have iae : Integrable (fun x => a x * e x) μ := heind.integrable_mul iA iE
  let c := coef p q
  let C := coef p (1-q)
  have hdom : ∀ᵐ x ∂μ, dist (V x) ≤ c*(a x*d x) + C*(a x*e x) := by
    filter_upwards [hA,hY,hU] with x hAx hYx hUx
    let v := |Y x-U x|
    let w := (t+U x)*min (U x) 1
    have hv : 0 ≤ v := abs_nonneg _
    have hw : 0 ≤ w := mul_nonneg (add_nonneg ht.1 hUx) (le_min hUx zero_le_one)
    have h := Real.rpow_le_rpow (abs_nonneg _) (perturbed_synchronous ht hAx hYx hUx) hp0
    rw [mul_assoc] at h
    have hh : dist (V x) ≤ (A x*(v+w))^p := by
      rw [mul_add]
      exact h
    rw [Real.mul_rpow hAx (add_nonneg hv hw)] at hh
    exact hh.trans (by
      have hw' := mul_le_mul_of_nonneg_left (weighted_rpow hv hw hp hq hq1)
        (Real.rpow_nonneg hAx p)
      change a x * (v+w)^p ≤ _
      convert hw' using 1
      dsimp [d,e,v,w,c,C]
      ring)
  have h := integral_mono_of_nonneg (ae_of_all μ (fun x => Real.rpow_nonneg (abs_nonneg _) p))
    ((iad.const_mul c).add (iae.const_mul C)) hdom
  rw [hdu] at h
  change (∫ x, d x ∂μ) ≤ ∫ x, c*(a x*d x)+C*(a x*e x) ∂μ at h
  rw [integral_add (iad.const_mul c) (iae.const_mul C), integral_const_mul, integral_const_mul,
    hdind.integral_fun_mul_eq_mul_integral iA.aestronglyMeasurable iD.aestronglyMeasurable,
    heind.integral_fun_mul_eq_mul_integral iA.aestronglyMeasurable iE.aestronglyMeasurable] at h
  change (∫ x, d x ∂μ) ≤ ((∫ x, a x ∂μ)*C)/(1-(∫ x, a x ∂μ)*c) * ∫ x, e x ∂μ
  have hm' : 0 < 1-(∫ x, a x ∂μ)*c := sub_pos.mpr hm
  rw [div_mul_eq_mul_div, le_div_iff₀ hm']
  linarith


theorem actual_uniform_absorption_large {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i))
    (ha : ∀ i x, 0 ≤ A i x) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {κ p : ℝ} (hk : 0 < κ) (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1) (hp : 1 ≤ p)
    (iA : Integrable (fun x => (A 0 x)^p) μ) (hm : (∫ x, (A 0 x)^p ∂μ) < 1)
    (K : ℝ) :
    ∃ C : ℝ, ∀ (t : ℝ), t ∈ Icc (0:ℝ) 1 →
    let Y : Ω → ℝ := fun x => limit t (fun i => A (i+1) x)
    let U : Ω → ℝ := fun x => t * (perpetuity (fun i => A (i+1)) x - 1)
    (∀ᵐ x ∂μ, Y x ≤ U x) →
    Integrable (fun x => (U x)^p) μ →
    Integrable (fun x => ((t+U x)*min (U x) 1)^p) μ →
    (∫ x, ((t+U x)*min (U x) 1)^p ∂μ) ≤ K*t^κ →
    (∫ x, |Y x-U x|^p ∂μ) ≤
      (C*K)*t^κ := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨q,hq,hq1,hqm⟩ := exists_absorption_weight hp0 hm
  let m := ∫ x, (A 0 x)^p ∂μ
  refine ⟨m*coef p (1-q)/(1-m*coef p q), ?_⟩
  intro t ht
  dsimp only
  let Y : Ω → ℝ := fun x => limit t (fun i => A (i+1) x)
  let U : Ω → ℝ := fun x => t * (perpetuity (fun i => A (i+1)) x - 1)
  intro hYU iU iE hE
  have hY : ∀ x, 0 ≤ Y x := fun x => limit_nonneg ht _ (fun i => ha (i+1) x)
  have hU : ∀ᵐ x ∂μ, 0 ≤ U x := hYU.mono (fun x hx => (hY x).trans hx)
  have mY : Measurable Y := limit_measurable ht _ (fun i => hA (i+1)) (fun i x => ha (i+1) x)
  have mU : Measurable U := measurable_const.mul
    ((ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval (fun i => hA (i+1)))).sub measurable_const)
  have iD : Integrable (fun x => |Y x-U x|^p) μ := by
    apply iU.mono' (((Real.continuous_rpow_const hp0).measurable.comp
      (continuous_abs.measurable.comp (mY.sub mU))).aestronglyMeasurable)
    filter_upwards [hYU] with x hx
    change ‖|Y x-U x|^p‖ ≤ (U x)^p
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonpos (sub_nonpos.mpr hx), neg_sub]
    exact Real.rpow_le_rpow (sub_nonneg.mpr hx) (by linarith [hY x]) hp0
  have stat := actual_joint_stationary μ t ht A hA ha hi hd hnot hk hki hroot
  have h := integrated_absorption_large μ (A 0) Y U ht hp hq hq1 (hA 0) mY mU
    (.of_forall (ha 0)) (.of_forall hY) hU stat.1 stat.2 iA iD iE hqm
  have hden : 0 ≤ 1-m*coef p q := sub_nonneg.mpr hqm.le
  have hC : 0 ≤ m*coef p (1-q)/(1-m*coef p q) := by
    refine div_nonneg ?_ hden
    unfold coef
    exact mul_nonneg (integral_nonneg (fun x => Real.rpow_nonneg (ha 0 x) _))
      (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _))
  exact h.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hE hC)


end ExcursionIntegratedPerturbation
