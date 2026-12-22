module

public import ExcursionSmoothing
public import ExcursionRamp
public import ExcursionFluxActual
public import ExcursionConvolutionFlux
public import ExcursionConvolutionOccupation
public import ExcursionDriftSign

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ExcursionBlackwell
open ExcursionHarmonicEnergy ExcursionConvolutionFlux

theorem potential_eq (F : Measure ℝ) [IsProbabilityMeasure F] :
    U F = Measure.dirac 0 + (U F).conv F := by
  unfold U
  rw [ExcursionRenewalEquation.sum_conv_right]
  ext s hs
  rw [add_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs,
    tsum_eq_zero_add' CompleteLattice.summable]
  rfl

theorem window_of_pin
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hna : ∀ c : ℝ, 0 < c → ¬ (∀ᵐ x ∂F, x ∈ AddSubgroup.zmultiples c))
    (C : ℝ≥0) (hu : ∀ b : ℝ, (U F) (Icc b (b+1)) ≤ (C:ℝ≥0∞))
    {c : ℝ} (hc : 0 ≤ c)
    (hpin : ∀ (φ : ℝ → ℝ) (R : ℝ), Measurable φ → Integrable φ → (∀ x, 0 ≤ φ x) →
      (∀ x ∉ Icc (-R) R, φ x = 0) →
      ∀ (v : ℕ → ℝ) (d M : ℝ), Tendsto v atTop atTop →
      Measurable (ExcursionSmooth.smooth (U F) φ) →
      (∀ x, |ExcursionSmooth.smooth (U F) φ x| ≤ M) →
      (∀ x, Integrable (fun z => φ (x-z)) (U F)) →
      (∀ x, Tendsto (fun n => ExcursionSmooth.smooth (U F) φ (v n+x)) atTop (𝓝 d)) →
      d = c * ∫ x, φ x)
    (b : ℝ) (hb : 0 < b) :
    Tendsto (fun t => (U F).real (Ioc t (t+b))) atTop (𝓝 (b*c)) := by
  let (n : ℕ) : IsProbabilityMeasure (convolutionPowers F n) := powers_prob F n
  let : SFinite (U F) := by unfold U; infer_instance
  apply ExcursionRamp.windows_from_caps (U F) C c hc hu _ b hb
  intro a d e he _
  let φ := ExcursionRamp.cap a d e
  let R := max |a| |d|
  have hR : 0 ≤ R := (abs_nonneg a).trans (le_max_left _ _)
  have hs : ∀ x ∉ Icc (-R) R, φ x = 0 := by
    intro x hx
    apply ExcursionRamp.cap_zero
    intro hx'
    have ha : -R ≤ a := by dsimp [R]; linarith [le_max_left |a| |d|, neg_abs_le a]
    have hd : d ≤ R := (le_abs_self d).trans (le_max_right _ _)
    exact hx ⟨ha.trans hx'.1.le, hx'.2.le.trans hd⟩
  have hL := ExcursionRamp.cap_lipschitz a d e
  have hn : ∀ x, 0 ≤ φ x := fun _ => ExcursionRamp.cap_nonneg _ _ _ _
  have hB : ∀ x, |φ x| ≤ e := fun x => by
    rw [abs_of_nonneg (hn x)]
    exact ExcursionRamp.cap_le he.le
  have hiφ : Integrable φ := (ExcursionSmooth.integrable_of_supported_bound volume
    (s := Icc (-R) R) measurableSet_Icc (by simp [Real.volume_Icc])
      hL.continuous.measurable hB hs).1
  obtain ⟨hi,M,hB',hL'⟩ := ExcursionWindowCap.smooth_control_from_unit (U F) φ hL hs hB C hu
  have hφ0 : Tendsto φ atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop R] with x hx
    exact (hs x (fun HH => (not_le_of_gt hx) HH.2)).symm
  exact ExcursionSmoothing.tendsto_of_pin F hna _ φ _ _ _ hL' hB' hφ0
    (ExcursionSmooth.smooth_renewal _ _ (potential_eq F) _ hL.continuous.measurable hn hi hL'.continuous)
    (fun v q hv hq => hpin φ R hL.continuous.measurable hiφ hn hs v q _
      hv hL'.continuous.measurable hB' hi hq)

theorem reflected_eq (φ : ℝ → ℝ) (hn : ∀ x, 0 ≤ φ x) (U : Measure ℝ)
    (hI : ∀ x, Integrable (fun z => φ (x-z)) U) (x : ℝ) :
    ENNReal.ofReal (ExcursionSmooth.smooth U φ x) =
      ExcursionFluxKernel.smoothReflected U (fun z => ENNReal.ofReal (φ (-z))) x := by
  unfold ExcursionSmooth.smooth ExcursionFluxKernel.smoothReflected
  rw [ofReal_integral_eq_lintegral_ofReal (hI x) (.of_forall fun _ => hn _)]
  apply lintegral_congr
  intro z
  simp only [neg_sub]

theorem reflected_flux_events (F : Measure ℝ) [IsProbabilityMeasure F] {θ : ℝ}
    (hθ : 0 < θ) (hsmall : (∫⁻ x, ENNReal.ofReal (Real.exp (-θ*x)) ∂F) < 1)
    (φ : ℝ → ℝ) {R : ℝ} (hs : ∀ x ∉ Icc (-R) R, φ x = 0)
    (v : ℕ → ℝ) (hv : Tendsto v atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ y, φ (-y) ≠ 0 →
      (∫⁻ w, ExcursionFluxPotential.upKernel F (w-(v n+y)) ∂(U F)) =
        1 + ∫⁻ w, ExcursionFluxPotential.downKernel F (w-(v n+y)) ∂(U F) := by
    filter_upwards [hv.eventually (eventually_ge_atTop R)] with n hnR
    intro y hy
    have hy' : -y ∈ Icc (-R) R := by
      by_contra hh
      exact hy (hs (-y) hh)
    have hby : 0 ≤ v n+y := by linarith [hy'.2]
    have hu : (fun w => ExcursionFluxPotential.upKernel F (w-(v n+y))) = ExcursionConvolutionFlux.up F (v n+y) := by
      funext w
      simp [ExcursionFluxPotential.upKernel, ExcursionConvolutionFlux.up, neg_sub]
    have hd : (fun w => ExcursionFluxPotential.downKernel F (w-(v n+y))) = down F (v n+y) := by
      funext w
      simp [ExcursionFluxPotential.downKernel, down, neg_sub, sub_pos]
    change (∫⁻ w, (fun w => ExcursionFluxPotential.upKernel F (w-(v n+y))) w ∂U F) = _
    rw [hu]
    have h := (ExcursionConvolutionFlux.flux F hθ hsmall (v n+y)).2.2
    rw [ite_eq_left hby] at h
    simpa only [← hd] using h

theorem finite_window
    (F : Measure ℝ) [IsProbabilityMeasure F] {θ : ℝ} (hθ : 0 < θ)
    (hsmall : (∫⁻ x, ENNReal.ofReal (Real.exp (-θ*x)) ∂F) < 1)
    (hna : ∀ c : ℝ, 0 < c → ¬ (∀ᵐ x ∂F, x ∈ AddSubgroup.zmultiples c))
    (hmean : Integrable (fun x : ℝ => x) F)
    (b : ℝ) (hb : 0 < b) :
    Tendsto (fun t => (U F).real (Ioc t (t+b))) atTop
      (𝓝 (b * (∫ x, x ∂F)⁻¹)) := by
  let (n : ℕ) : IsProbabilityMeasure (convolutionPowers F n) := powers_prob F n
  let : SFinite (U F) := by unfold U; infer_instance
  let m := ∫⁻ x, ENNReal.ofReal (Real.exp (-θ*x)) ∂F
  have hEi : Integrable (fun x => Real.exp (-θ*x)) F := by
    refine ⟨(Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (Real.exp_pos _).le)]
    exact hsmall.trans ENNReal.one_lt_top
  have hEr : ∫ x, Real.exp (-θ*x) ∂F < 1 := by
    have h := ENNReal.toReal_lt_toReal (ne_of_lt (hsmall.trans ENNReal.one_lt_top))
      ENNReal.one_ne_top
    have h := h.mpr hsmall
    rw [← ofReal_integral_eq_lintegral_ofReal hEi (.of_forall fun _ => (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le), ENNReal.toReal_one] at h
    exact h
  have hμ := ExcursionDriftSign.mean_positive F hθ hmean hEi hEr
  let C₀ := ENNReal.ofReal (Real.exp θ) * (1-m)⁻¹
  have hC₀ : C₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hsmall)))
  apply window_of_pin F hna C₀.toNNReal (fun a => by
      rw [ENNReal.coe_toNNReal hC₀]
      exact ExcursionConvolutionOccupation.uniform_unit_potential F hθ a)
    (inv_nonneg.mpr hμ.le) _ b hb
  intro φ R hφ hiφ hn hs v d M hv hHm hMb hI hl
  let H := ExcursionSmooth.smooth (U F) φ
  let ψ : ℝ → ℝ := fun y => φ (-y)
  have hf := reflected_flux_events F hθ hsmall φ hs v hv
  have hp := ExcursionFluxKernel.density_actual_finite F (U F) hmean ψ H
    (hφ.comp measurable_neg) ((Measure.measurePreserving_neg volume).integrable_comp hiφ.aestronglyMeasurable |>.2 hiφ)
    (fun _ => hn _) hHm (fun _ => integral_nonneg (fun _ => hn _))
    (reflected_eq φ hn _ hI) v M d (fun x => (le_abs_self _).trans (hMb x)) hl hf
  rw [show (∫ x, ψ x) = ∫ x, φ x from integral_neg_eq_self φ volume] at hp
  have hp' := (eq_div_iff hμ.ne').2 hp
  simpa only [div_eq_mul_inv, mul_comm] using hp'

end ExcursionBlackwell

namespace ExcursionBlackwell
open ExcursionHarmonicEnergy ExcursionConvolutionFlux

theorem infinite_window
    (F : Measure ℝ) [IsProbabilityMeasure F] {θ : ℝ} (hθ : 0 < θ)
    (hsmall : (∫⁻ x, ENNReal.ofReal (Real.exp (-θ*x)) ∂F) < 1)
    (hna : ∀ c : ℝ, 0 < c → ¬ (∀ᵐ x ∂F, x ∈ AddSubgroup.zmultiples c))
    (hpos : (∫⁻ x, ENNReal.ofReal x ∂F) = ⊤)
    (b : ℝ) (hb : 0 < b) :
    Tendsto (fun t => (U F).real (Ioc t (t+b))) atTop (𝓝 0) := by
  let (n : ℕ) : IsProbabilityMeasure (convolutionPowers F n) := powers_prob F n
  let : SFinite (U F) := by unfold U; infer_instance
  let m := ∫⁻ x, ENNReal.ofReal (Real.exp (-θ*x)) ∂F
  have hEi : Integrable (fun x => Real.exp (-θ*x)) F := by
    refine ⟨(Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (Real.exp_pos _).le)]
    exact hsmall.trans ENNReal.one_lt_top
  have hNegI := ExcursionDriftSign.negative_integrable F hθ hEi
  have hneg : (∫⁻ x, ENNReal.ofReal (-x) ∂F) < ⊤ := by
    have hi := (hasFiniteIntegral_iff_ofReal (f := fun x : ℝ => max (-x) 0)
      (.of_forall fun _ => le_max_right _ _)).1 hNegI.2
    convert hi using 1
    apply lintegral_congr
    intro x
    by_cases hh : 0 ≤ -x
    · rw [max_eq_left hh]
    · rw [max_eq_right (le_of_not_ge hh), ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hh)]
  let C₀ := ENNReal.ofReal (Real.exp θ) * (1-m)⁻¹
  have hC₀ : C₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hsmall)))
  have hU (a : ℝ) : (U F) (Icc a (a+1)) ≤ (C₀.toNNReal:ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal hC₀]
    exact ExcursionConvolutionOccupation.uniform_unit_potential F hθ a
  have hh := window_of_pin F hna C₀.toNNReal hU (c := 0) le_rfl ?_ b hb
  · simpa only [mul_zero] using hh
  intro φ R hφ hiφ hn hs v d M hv hHm hMb hI hl
  let H := ExcursionSmooth.smooth (U F) φ
  let ψ : ℝ → ℝ := fun y => φ (-y)
  have hf := reflected_flux_events F hθ hsmall φ hs v hv
  have hp := ExcursionFluxKernel.density_actual_infinite_moments F (U F) hneg hpos ψ H
    (hφ.comp measurable_neg) ((Measure.measurePreserving_neg volume).integrable_comp
      hiφ.aestronglyMeasurable |>.2 hiφ)
    (fun _ => hn _) hHm (fun _ => integral_nonneg (fun _ => hn _))
    (reflected_eq φ hn _ hI) v M d (fun x => (le_abs_self _).trans (hMb x)) hl hf
  simpa only [zero_mul] using hp

end ExcursionBlackwell

namespace ExcursionBlackwell
open ExcursionConvolutionFlux

noncomputable def density (F : Measure ℝ) : ℝ := by
  classical exact if Integrable (fun x : ℝ => x) F then (∫ x, x ∂F)⁻¹ else 0

theorem window
    (F : Measure ℝ) [IsProbabilityMeasure F] {θ : ℝ} (hθ : 0 < θ)
    (hsmall : (∫⁻ x, ENNReal.ofReal (Real.exp (-θ*x)) ∂F) < 1)
    (hna : ∀ c : ℝ, 0 < c → ¬ (∀ᵐ x ∂F, x ∈ AddSubgroup.zmultiples c))
    (b : ℝ) (hb : 0 < b) :
    Tendsto (fun t => (U F).real (Ioc t (t+b))) atTop (𝓝 (b*density F)) := by
  classical
  by_cases hi : Integrable (fun x : ℝ => x) F
  · simpa only [density, ite_eq_left hi] using finite_window F hθ hsmall hna hi b hb
  · have he : Integrable (fun x => Real.exp (-θ*x)) F := by
      refine ⟨(Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (Real.exp_pos _).le)]
      exact hsmall.trans ENNReal.one_lt_top
    have hp := ExcursionDriftSign.positive_infinite_of_nonintegrable F hθ he hi
    simpa only [density, ite_eq_right hi, mul_zero] using infinite_window F hθ hsmall hna hp b hb

end ExcursionBlackwell
