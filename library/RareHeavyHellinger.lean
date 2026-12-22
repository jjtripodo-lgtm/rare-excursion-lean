module

public import RarePoissonDrift
public import RareCutoffPowerMoment

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace RareHeavyHellinger
open RareCutoffCompound
noncomputable section

def H (h x : ℝ) := (Real.sqrt (1+h*x)-1)^2

theorem h_measurable (h : ℝ) : Measurable (H h) := by
  unfold H
  fun_prop

theorem half_compensation {h x : ℝ} (hy : 0 ≤ h*x) :
    (1+h*x)^(1/2:ℝ)-1-(1/2:ℝ)*h*x = -(H h x)/2 := by
  rw [← Real.sqrt_eq_rpow]
  unfold H
  nlinarith [Real.sq_sqrt (show 0 ≤ 1+h*x by linarith)]

theorem h_integrable {κ R h : ℝ} (hk1 : 1 < κ) (hk2 : κ < 2)
    (hR : 0 ≤ R) (hh : 0 ≤ h) :
    Integrable (H h) (RarePoissonIntensity.intensity κ R) := by
  have ae_pos : ∀ᵐ x ∂RarePoissonIntensity.intensity κ R, 0 < x :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (μ := volume) measurableSet_Ioi)
  apply (logDrift_integrable hk1 hk2 hR hh).norm.mono' (h_measurable h).aestronglyMeasurable
  filter_upwards [ae_pos] with x hx
  have hy := mul_nonneg hh hx.le
  have hz : 0 < 1+h*x := by linarith
  have hs := Real.sqrt_pos.2 hz
  have hs2 := Real.sq_sqrt hz.le
  have hl : Real.log (1+h*x) = 2*Real.log (Real.sqrt (1+h*x)) := by
    have he := Real.log_pow (Real.sqrt (1+h*x)) 2
    rw [hs2] at he
    simpa using he
  have h1 := Real.log_le_sub_one_of_pos hs
  change ‖H h x‖ ≤ ‖logDrift h x‖
  unfold H logDrift
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ -(Real.log (1+h*x)-h*x) := by rw [hl]; nlinarith
    _ ≤ |Real.log (1+h*x)-h*x| := neg_le_abs _

theorem h_pos {κ R h : ℝ} (hk1 : 1 < κ) (hk2 : κ < 2) (hR : 0 < R) (hh : 0 < h) :
    0 < ∫ x, H h x ∂RarePoissonIntensity.intensity κ R := by
  have hi := h_integrable hk1 hk2 hR.le hh.le
  have he (x : ℝ) (hx : 0 < x) : 0 < H h x := by
    unfold H
    apply sq_pos_of_ne_zero
    intro hzero
    have hs : Real.sqrt (1+h*x) = 1 := sub_eq_zero.mp hzero
    have hs2 := Real.sq_sqrt (show 0 ≤ 1+h*x by positivity)
    rw [hs] at hs2
    nlinarith [mul_pos hh hx]
  have hμ : (RarePoissonIntensity.intensity κ R) (Ioi 1) ≠ 0 := by
    have hp := levyCut_nonzero (by linarith : 0 < κ) hR (by norm_num : (0:ℝ)<1)
    simpa [levyCut,Measure.restrict_apply_univ] using hp
  have hn : 0 ≤ᵐ[RarePoissonIntensity.intensity κ R] H h := .of_forall fun x => sq_nonneg _
  rw [integral_pos_iff_support_of_nonneg_ae hn hi]
  exact lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hμ) (measure_mono (fun x hx =>
    Function.mem_support.2 (he x (zero_lt_one.trans hx)).ne'))

theorem cutoff_affinity {κ R h δ : ℝ} (hk1 : 1 < κ) (hk2 : κ < 2) (hR : 0 < R)
    (hh : 0 ≤ h) (hδ : 0 < δ) :
    (∫⁻ x, ENNReal.ofReal (Real.sqrt (Real.exp x)) ∂levyLogLaw κ R h δ) =
      ENNReal.ofReal (Real.exp (-(∫ x, H h x ∂levyCut κ R δ)/2)) := by
  have hp : ∀ᵐ x ∂levyCut κ R δ, 0 ≤ h*x := by
    filter_upwards [ae_restrict_mem (μ := RarePoissonIntensity.intensity κ R) measurableSet_Ioi] with x hx
    exact mul_nonneg hh (hδ.trans hx).le
  have he : (fun x : ℝ => (1+h*x)^(1/2:ℝ)-1-(1/2:ℝ)*h*x) =ᵐ[levyCut κ R δ]
      fun x => -(H h x)/2 := hp.mono (fun _ hx => half_compensation hx)
  have hI : Integrable (fun x => -(H h x)/2) (levyCut κ R δ) :=
    ((h_integrable hk1 hk2 hR.le hh).restrict.neg).div_const _
  have hh' := cutoff_power_moment hk1 hR hδ hh (hI.congr he.symm)
  rw [integral_congr_ae he,integral_div,integral_neg] at hh'
  have ee (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp ((1/2:ℝ)*x) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  simpa only [ee] using hh'


theorem sqrt_diff_sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x-Real.sqrt y)^2 ≤ |x-y| := by
  have hx' := Real.sq_sqrt hx
  have hy' := Real.sq_sqrt hy
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hh := mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr (Real.sqrt_le_sqrt h))
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hh := mul_nonneg (Real.sqrt_nonneg y) (sub_nonneg.mpr (Real.sqrt_le_sqrt h))
    nlinarith

theorem sqrt_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) :
    Integrable (fun x => Real.sqrt (f x)) μ := by
  apply ((integrable_const (1:ℝ)).add hf).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
    hf.aestronglyMeasurable)
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt (f x) ≤ 1+f x
  nlinarith [Real.sq_sqrt (hn x), sq_nonneg (Real.sqrt (f x) - 1/2)]

theorem affinity_of_L1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hfn : ∀ n x, 0 ≤ f n x) (hgn : ∀ x, 0 ≤ g x)
    (h : Tendsto (fun n => ∫ x, |f n x-g x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, Real.sqrt (f n x) ∂μ) atTop (𝓝 (∫ x, Real.sqrt (g x) ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have E := h.eventually (eventually_lt_nhds (show 0 < (ε/2)^2 by positivity))
  filter_upwards [E] with n hn
  let b := ε/2
  have hb : 0 < b := by dsimp [b]; positivity
  have hpt (x : Ω) : |Real.sqrt (f n x)-Real.sqrt (g x)| ≤
      b + |f n x-g x|/b := by
    have hh := sqrt_diff_sq_le (hfn n x) (hgn x)
    rw [← sq_abs] at hh
    by_contra! hbad
    have hmul := mul_lt_mul_of_pos_right hbad hb
    rw [add_mul,div_mul_cancel₀ _ hb.ne'] at hmul
    have h1 : b < |Real.sqrt (f n x)-Real.sqrt (g x)| := by
      nlinarith [div_nonneg (abs_nonneg (f n x-g x)) hb.le]
    have h2 := mul_lt_mul_of_pos_left h1
      (lt_of_lt_of_le hb (le_of_lt h1))
    nlinarith
  have hi := sqrt_integrable μ (hf n) (hfn n)
  have hj := sqrt_integrable μ hg hgn
  have hm := integral_mono (hi.sub hj).abs
    ((integrable_const b).add (((hf n).sub hg).abs.div_const b)) hpt
  have he : (∫ x, b+|f n x-g x|/b ∂μ) = b + (∫ x, |f n x-g x| ∂μ)/b := by
    have ii : Integrable (fun x => |f n x-g x|/b) μ := ((hf n).sub hg).abs.div_const b
    rw [integral_add (integrable_const b) ii]
    change (∫ _ : Ω, b ∂μ) + (∫ x, |f n x-g x|/b ∂μ) = _
    rw [integral_div (μ := μ) b (fun x => |f n x-g x|)]
    simp
  change (∫ x, |Real.sqrt (f n x)-Real.sqrt (g x)| ∂μ) ≤ ∫ x, b+|f n x-g x|/b ∂μ at hm
  rw [he] at hm
  have hz : b + (∫ x, |f n x-g x| ∂μ)/b < ε := by
    have hh := (div_lt_iff₀ hb).2 (show (∫ x, |f n x-g x| ∂μ) < b*b by
      simpa only [b,pow_two] using hn)
    dsimp [b] at hh ⊢
    linarith
  rw [Real.dist_eq,← integral_sub hi hj]
  exact (abs_integral_le_integral_abs.trans hm).trans_lt hz


theorem cutoff_H_tendsto {κ R h : ℝ} (hk1 : 1 < κ) (hk2 : κ < 2)
    (hR : 0 ≤ R) (hh : 0 ≤ h) :
    Tendsto (fun δ : ℝ => ∫ x, H h x ∂levyCut κ R δ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, H h x ∂RarePoissonIntensity.intensity κ R)) := by
  let μ := RarePoissonIntensity.intensity κ R
  have hi := h_integrable hk1 hk2 hR hh
  have hpos : ∀ᵐ x ∂μ, 0 < x := (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (μ := volume) measurableSet_Ioi)
  simp only [levyCut, ← integral_indicator measurableSet_Ioi]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖H h x‖)
    (Eventually.of_forall fun δ => hi.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun δ => ae_of_all _ fun x => ?_) hi.norm ?_
  · by_cases hx : x ∈ Ioi δ
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,norm_zero]
      exact norm_nonneg _
  · filter_upwards [hpos] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_lt_nhds hx).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with δ hδ
    exact (indicator_of_mem hδ _).symm

/-- An exact common-tape affinity. The only coupling inputs are the proved
cutoff pushforwards and L¹ convergence of positive likelihoods. -/
theorem common_tape_affinity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {κ R h : ℝ} (hk1 : 1 < κ) (hk2 : κ < 2) (hR : 0 < R)
    (hh : 0 ≤ h) (F : ℕ → Ω → ℝ) (G : Ω → ℝ) (mF : ∀ n, Measurable (F n))
    (hmap : ∀ n, μ.map (F n) = levyLogLaw κ R h (delta n))
    (hI : Integrable (fun x => Real.exp (G x)) μ)
    (hL1 : Tendsto (fun n => ∫ x, |Real.exp (F n x)-Real.exp (G x)| ∂μ) atTop (𝓝 0)) :
    (∫ x, Real.sqrt (Real.exp (G x)) ∂μ) =
      Real.exp (-(∫ x, H h x ∂RarePoissonIntensity.intensity κ R)/2) := by
  have hm (n : ℕ) : (∫⁻ x, ENNReal.ofReal (Real.exp (F n x)) ∂μ) = 1 := by
    have hh' : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp x)) :=
      Real.measurable_exp.ennreal_ofReal
    rw [← lintegral_map hh' (mF n),hmap]
    exact cutoff_likelihood_mean_one hk1 hR (delta_pos n) hh
  have hf (n : ℕ) : Integrable (fun x => Real.exp (F n x)) μ := by
    refine ⟨((mF n).exp).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le),hm]
    exact ENNReal.one_lt_top
  have h1 := affinity_of_L1 μ (fun n x => Real.exp (F n x)) (fun x => Real.exp (G x))
    hf hI (fun _ _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) hL1
  have he (n : ℕ) : (∫ x, Real.sqrt (Real.exp (F n x)) ∂μ) =
      Real.exp (-(∫ x, H h x ∂levyCut κ R (delta n))/2) := by
    have mm : Measurable (fun x : ℝ => Real.sqrt (Real.exp x)) := by fun_prop
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => Real.sqrt_nonneg _)
      (mm.comp (mF n)).aestronglyMeasurable,
      ← lintegral_map mm.ennreal_ofReal (mF n), hmap,
      cutoff_affinity hk1 hk2 hR hh (delta_pos n), ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp_rw [he] at h1
  have h2 := ((cutoff_H_tendsto hk1 hk2 hR.le hh).comp delta_tendsto).neg.div_const (2:ℝ)
  exact tendsto_nhds_unique h1 (Real.continuous_exp.continuousAt.tendsto.comp h2)

theorem intensity_scale (κ R : ℝ) (hR : 0 ≤ R) :
    RarePoissonIntensity.intensity κ R =
      ENNReal.ofReal R • RarePoissonIntensity.intensity κ 1 := by
  unfold RarePoissonIntensity.intensity
  simp only [one_mul]
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ (-1-κ))) := (measurable_id.pow_const _).ennreal_ofReal
  rw [← withDensity_smul _ hm]
  congr 1
  funext x
  exact ENNReal.ofReal_mul hR

theorem intensity_H_scale {κ R h : ℝ} (hR : 0 ≤ R) :
    (∫ x, H h x ∂RarePoissonIntensity.intensity κ R) =
      R * ∫ x, H h x ∂RarePoissonIntensity.intensity κ 1 := by
  rw [intensity_scale κ R hR, integral_smul_measure, ENNReal.toReal_ofReal hR,smul_eq_mul]


theorem overlap_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hi : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) (hm : (∫ x, f x ∂μ) = 1)
    {b : ℝ} (hb : 0 < b) :
    let A := ∫ x, Real.sqrt (f x) ∂μ
    let T := ∫ x, min 1 (f x) ∂μ
    T ≤ A ∧ A - b - 2*(1-A)/b ≤ T ∧ 0 ≤ T ∧ T ≤ 1 := by
  dsimp only
  have hs := sqrt_integrable μ hi hn
  have mi : Integrable (fun x => min 1 (f x)) μ := by
    have mc : Continuous (fun x : ℝ => min 1 x) := continuous_const.min continuous_id
    apply (integrable_const (1:ℝ)).mono' (mc.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    filter_upwards [] with x
    change ‖min 1 (f x)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (hn x))]
    exact min_le_left _ _
  have hpt (x : Ω) : min 1 (f x) ≤ Real.sqrt (f x) := by
    rcases le_total 1 (f x) with h|h
    · rw [min_eq_left h]
      simpa using Real.sqrt_le_sqrt h
    · rw [min_eq_right h]
      nlinarith [Real.sq_sqrt (hn x), Real.sqrt_nonneg (f x),
        Real.sqrt_le_sqrt h, Real.sqrt_one]
  have hsq : Integrable (fun x => (Real.sqrt (f x)-1)^2) μ := by
    have he (x : Ω) : (Real.sqrt (f x)-1)^2 = f x - 2*Real.sqrt (f x)+1 := by
      nlinarith [Real.sq_sqrt (hn x)]
    simp_rw [he]
    exact (hi.sub (hs.const_mul 2)).add (integrable_const _)
  have hsqI : (∫ x, (Real.sqrt (f x)-1)^2 ∂μ) = 2*(1-∫ x, Real.sqrt (f x) ∂μ) := by
    have he (x : Ω) : (Real.sqrt (f x)-1)^2 = f x - 2*Real.sqrt (f x)+1 := by
      nlinarith [Real.sq_sqrt (hn x)]
    simp_rw [he]
    have hi' : Integrable (fun x => f x-2*Real.sqrt (f x)) μ := hi.sub (hs.const_mul 2)
    rw [integral_add hi' (integrable_const _), integral_sub hi (hs.const_mul 2), integral_const_mul, hm]
    simp
    ring
  have hp (x : Ω) : Real.sqrt (f x)-min 1 (f x) ≤ b+(Real.sqrt (f x)-1)^2/b := by
    let s := Real.sqrt (f x)
    have h1 : s-min 1 (f x) ≤ |s-1| := by
      rcases le_total 1 (f x) with h|h
      · rw [min_eq_left h]
        exact le_abs_self _
      · have h' : s ≤ 1 := by simpa [s] using Real.sqrt_le_sqrt h
        rw [min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h')]
        nlinarith [Real.sq_sqrt (hn x), sq_nonneg (s-1)]
    apply h1.trans
    have he := sq_nonneg (|s-1|-b)
    rw [sub_sq,sq_abs] at he
    have hh : |s-1|-b ≤ (s-1)^2/b := (le_div_iff₀ hb).2 (by
      nlinarith [mul_nonneg (abs_nonneg (s-1)) hb.le])
    linarith
  have iP : Integrable (fun x => (Real.sqrt (f x)-1)^2/b) μ := hsq.div_const _
  have ibound := integral_mono (hs.sub mi) ((integrable_const b).add iP) hp
  change (∫ x, Real.sqrt (f x)-min 1 (f x) ∂μ) ≤ ∫ x, b+(Real.sqrt (f x)-1)^2/b ∂μ at ibound
  rw [integral_sub hs mi,integral_add (integrable_const b) iP,
    integral_div (μ := μ) b (fun x => (Real.sqrt (f x)-1)^2),hsqI] at ibound
  simp only [integral_const,probReal_univ,one_smul] at ibound
  refine ⟨integral_mono mi hs hpt,by linarith,integral_nonneg fun _ => le_min zero_le_one (hn _),?_⟩
  calc
    _ ≤ ∫ _ : Ω, (1:ℝ) ∂μ := integral_mono mi (integrable_const _) (fun _ => min_le_left _ _)
    _ = _ := by simp


theorem overlap_exposure_limits {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℝ → Measure Ω) [∀ R, IsProbabilityMeasure (μ R)]
    (f : ℝ → Ω → ℝ) (hf : ∀ R > 0, Integrable (f R) (μ R))
    (hn : ∀ R > 0, ∀ x, 0 ≤ f R x) (hm : ∀ R > 0, (∫ x, f R x ∂μ R) = 1)
    {c : ℝ} (hc : 0 < c)
    (hA : ∀ R > 0, (∫ x, Real.sqrt (f R x) ∂μ R) = Real.exp (-c*R)) :
    let r := fun R => ∫ x, min 1 (f R x) ∂μ R
    Tendsto r (𝓝[>] (0:ℝ)) (𝓝 1) ∧ Tendsto r atTop (𝓝 0) := by
  dsimp only
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let b := ε/2
    have hb : 0 < b := by dsimp [b]; positivity
    have hex : Tendsto (fun R : ℝ => Real.exp (-c*R)) (𝓝[>] 0) (𝓝 1) := by
      have hh : Tendsto (fun R : ℝ => -c*R) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero,id_eq] using
          ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).const_mul (-c)
      simpa only [Real.exp_zero,Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hh
    have hL : Tendsto (fun R : ℝ => Real.exp (-c*R) - b - 2*(1-Real.exp (-c*R))/b)
        (𝓝[>] 0) (𝓝 (1-b)) := by
      have he := (hex.sub_const b).sub (((tendsto_const_nhds (x := (1:ℝ))).sub hex).const_mul 2 |>.div_const b)
      simpa only [sub_self,mul_zero,zero_div,sub_zero] using he
    have he := hL.eventually (eventually_gt_nhds (show 1-ε < 1-b by dsimp [b]; linarith))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0),he] with R hR hE
    have hbds := overlap_bounds (μ R) (f R) (hf R hR) (hn R hR) (hm R hR) hb
    dsimp only at hbds
    rw [hA R hR] at hbds
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hbds.2.2.2),neg_sub]
    linarith [hbds.2.1]
  · rw [Metric.tendsto_nhds]
    intro ε he
    have hx : Tendsto (fun R : ℝ => Real.exp (-c*R)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc)).2 tendsto_id)
    filter_upwards [eventually_ge_atTop (1:ℝ),hx.eventually (eventually_lt_nhds he)] with R hR hh
    have hp : 0 < R := by linarith
    have hb := overlap_bounds (μ R) (f R) (hf R hp) (hn R hp) (hm R hp) (show 0 < (1:ℝ) by norm_num)
    dsimp only at hb
    rw [hA R hp] at hb
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hb.2.2.1]
    exact hb.1.trans_lt hh

end
end RareHeavyHellinger
