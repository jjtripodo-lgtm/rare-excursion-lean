module

public import ExcursionConcreteRenewal
public import ExcursionRenewalResidual
public import ExcursionTiltedDrift

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace ExcursionRenewalEquation
open ExcursionHarmonicEnergy
noncomputable section

def tiltedLog (ν : Measure ℝ≥0) (κ : ℝ) : Measure ℝ :=
  Measure.map (fun a : ℝ≥0 => Real.log (a : ℝ)) (ν.withDensity (density κ))

theorem density_meas (κ : ℝ) : Measurable (density κ) :=
  (measurable_subtype_coe.pow_const κ).ennreal_ofReal

theorem tiltedLog_prob (ν : Measure ℝ≥0) {κ : ℝ}
    (hr : ∫⁻ a, density κ a ∂ν = 1) : IsProbabilityMeasure (tiltedLog ν κ) := by
  have hm : Measurable (fun a : ℝ≥0 => Real.log (a:ℝ)) := Real.measurable_log.comp measurable_subtype_coe
  constructor
  rw [tiltedLog, Measure.map_apply_of_aemeasurable hm.aemeasurable MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hr]

theorem tiltedLog_lintegral (ν : Measure ℝ≥0) {κ p : ℝ} (hp : 0 < p) (hpk : p < κ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (-(κ-p)*w)) ∂tiltedLog ν κ) =
      ∫⁻ a, density p a ∂ν := by
  have hlog : Measurable (fun a : ℝ≥0 => Real.log (a : ℝ)) := Real.measurable_log.comp (measurable_subtype_coe : Measurable ((↑) : ℝ≥0 → ℝ))
  have he : Measurable (fun w : ℝ => ENNReal.ofReal (Real.exp (-(κ-p)*w))) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal
  have hme : Measurable (fun a : ℝ≥0 => ENNReal.ofReal (Real.exp (-(κ-p)*Real.log (a:ℝ)))) := he.comp hlog
  rw [tiltedLog, lintegral_map he hlog, lintegral_withDensity_eq_lintegral_mul _ (density_meas κ) hme]
  apply lintegral_congr
  intro a
  simp only [Pi.mul_apply]
  rcases (a.property).eq_or_lt with hz | ha
  · have ha0 : a = 0 := Subtype.ext hz.symm
    subst a
    simp [density, Real.zero_rpow hp.ne', Real.zero_rpow (hp.trans hpk).ne']
  · unfold density
    have hh : (a:ℝ)^(-(κ-p)) = Real.exp (-(κ-p)*Real.log (a:ℝ)) := (Real.rpow_def_of_pos ha _).trans (congrArg Real.exp (mul_comm _ _))
    rw [← ENNReal.ofReal_mul (show 0 ≤ (a:ℝ)^κ from Real.rpow_nonneg ha.le _),
      ← hh]
    apply congrArg ENNReal.ofReal
    exact (Real.rpow_add ha κ (-(κ-p))).symm.trans (congrArg (fun t : ℝ => (a:ℝ)^t) (by ring))

theorem convolution_exp (F : Measure ℝ) [IsProbabilityMeasure F] (b : ℝ) (n : ℕ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (b*w)) ∂convolutionPowers F n) =
      (∫⁻ w, ENNReal.ofReal (Real.exp (b*w)) ∂F)^n := by
  have he : Measurable (fun w : ℝ => ENNReal.ofReal (Real.exp (b*w))) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal
  induction n with
  | zero => simp [convolutionPowers, lintegral_dirac]
  | succ n ih =>
    let _ := powers_prob F n
    rw [convolutionPowers, Measure.lintegral_conv he, pow_succ, ← ih]
    conv_lhs =>
      arg 2
      intro x
      arg 2
      intro y
      rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_mul_const'' _ he.aemeasurable]

theorem scaled_meas (μ : Measure ℝ) (κ : ℝ) : Measurable (scaled μ κ) :=
  ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal).mul (tail_meas μ)

theorem forcing_meas (ν : Measure ℝ≥0) (μ : Measure ℝ) [SFinite ν] [SFinite μ]
    (κ : ℝ) : Measurable (forcing ν μ κ) := by
  let f : ℝ → (ℝ≥0 × ℝ) → ℝ≥0∞ := fun z => (slab z).indicator 1
  have hh : Measurable (Function.uncurry f) := by
    let t : Set (ℝ × (ℝ≥0 × ℝ)) := {q | q.2 ∈ slab q.1}
    have h1 : Measurable (fun q : ℝ × (ℝ≥0 × ℝ) => (q.2.1:ℝ) * q.2.2) :=
      ((measurable_subtype_coe.comp measurable_fst).comp measurable_snd).mul (measurable_snd.comp measurable_snd)
    have h2 : Measurable (fun q : ℝ × (ℝ≥0 × ℝ) => Real.exp q.1) :=
      Real.measurable_exp.comp measurable_fst
    have ht : MeasurableSet t :=
      (measurableSet_le h1 h2).inter (measurableSet_lt h2 (measurable_const.add h1))
    exact (measurable_const (a := (1 : ℝ≥0∞))).indicator ht
  have hi := hh.lintegral_prod_right (ν := ν.prod μ)
  have hp : Measurable (fun z => (ν.prod μ) (slab z)) := by
    convert hi using 1
    ext z
    have hp1 : Measurable (fun q : ℝ≥0 × ℝ => (q.1:ℝ)*q.2) :=
      (measurable_subtype_coe.comp measurable_fst).mul measurable_snd
    exact (lintegral_indicator_one ((measurableSet_le hp1 measurable_const).inter
      (measurableSet_lt measurable_const (measurable_const.add hp1)))).symm
  exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal.mul hp

theorem renewal_tiltedLog (ν : Measure ℝ≥0) (μ : Measure ℝ) [SFinite μ]
    {κ : ℝ} (hk : 0 < κ)
    (fixed : Measure.map (fun q : ℝ≥0 × ℝ => 1+(q.1:ℝ)*q.2) (ν.prod μ) = μ) (z : ℝ) :
    scaled μ κ z = forcing ν μ κ z + convolutionAt (tiltedLog ν κ) (scaled μ κ) z := by
  have hm : Measurable (fun a : ℝ≥0 => Real.log (a:ℝ)) :=
    Real.measurable_log.comp measurable_subtype_coe
  unfold convolutionAt tiltedLog
  have hsc : Measurable (fun w : ℝ => scaled μ κ (z-w)) := (scaled_meas μ κ).comp (measurable_const.sub measurable_id)
  rw [lintegral_map hsc hm]
  exact renewal ν μ hk fixed z

theorem residual_convolution (ν : Measure ℝ≥0) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {κ p : ℝ} (hp : 0 < p) (hpk : p < κ)
    (hr : ∫⁻ a, density κ a ∂ν = 1) (hm1 : (∫⁻ a, density p a ∂ν) < 1)
    (hm : Integrable (fun x : ℝ => x^p) μ) (hn : ∀ᵐ x ∂μ, 0 ≤ x) (z : ℝ) :
    Tendsto (fun n => convolutionAt (convolutionPowers (tiltedLog ν κ) n) (scaled μ κ) z) atTop (𝓝 0) := by
  let _ := tiltedLog_prob ν hr
  let C := (∫ x, x^p ∂μ) * Real.exp ((κ-p)*z)
  have hC : 0 ≤ C := mul_nonneg (integral_nonneg_of_ae
    (hn.mono fun _ hx => Real.rpow_nonneg hx p)) (Real.exp_pos _).le
  let m := ∫⁻ a, density p a ∂ν
  have hb (n : ℕ) :
      convolutionAt (convolutionPowers (tiltedLog ν κ) n) (scaled μ κ) z ≤ ENNReal.ofReal C * m^n := by
    unfold convolutionAt
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(κ-p)*x))
            ∂convolutionPowers (tiltedLog ν κ) n := by
        apply lintegral_mono
        intro x
        have h := scaled_moment_le μ hp hm hn (z-x) (κ := κ)
        rw [mul_sub, sub_eq_add_neg ((κ-p)*z), Real.exp_add, ← mul_assoc, ← neg_mul] at h
        change scaled μ κ (z-x) ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(κ-p)*x))
        rwa [← ENNReal.ofReal_mul hC]
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, convolution_exp,
                        tiltedLog_lintegral ν hp hpk]
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hm1
  have ht' : Tendsto (fun n : ℕ => ENNReal.ofReal C * m^n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' (fun _ => bot_le) hb

theorem renewal_series (ν : Measure ℝ≥0) (μ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {κ p : ℝ} (hp : 0 < p) (hpk : p < κ)
    (hr : ∫⁻ a, density κ a ∂ν = 1) (hm1 : (∫⁻ a, density p a ∂ν) < 1)
    (hm : Integrable (fun x : ℝ => x^p) μ) (hn : ∀ᵐ x ∂μ, 0 ≤ x)
    (fixed : Measure.map (fun q : ℝ≥0 × ℝ => 1+(q.1:ℝ)*q.2) (ν.prod μ) = μ) (z : ℝ) :
    scaled μ κ z =
      convolutionAt (Measure.sum (convolutionPowers (tiltedLog ν κ))) (forcing ν μ κ) z := by
  let _ := tiltedLog_prob ν hr
  exact from_convolution_iteration _ _ _ (scaled_meas μ κ) (forcing_meas ν μ κ)
    (renewal_tiltedLog ν μ (hp.trans hpk) fixed) z (residual_convolution ν μ hp hpk hr hm1 hm hn z)

end
end ExcursionRenewalEquation
