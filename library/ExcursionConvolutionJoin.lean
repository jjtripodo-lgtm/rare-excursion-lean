module

public import ExcursionLogRemainderFTC
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open MeasureTheory Set
namespace ExcursionRenewalDesmoothing
noncomputable def tilted (k : ℝ) (T : ℝ → ℝ) (x : ℝ) :=
  Real.exp (k*x) * T x

theorem bounded_window (k : ℝ) (hk : 0 ≤ k) (T : ℝ → ℝ)
    (hn : ∀ x, 0 ≤ T x) (hm : Antitone T)
    (z b : ℝ) (hb : 0 ≤ b)
    (hf : IntervalIntegrable (tilted k T) volume z (z+b))
    (hback : IntervalIntegrable (tilted k T) volume (z-b) z) :
    (∫ x in z..z+b, tilted k T x) ≤ b * (Real.exp (k*b) * tilted k T z) ∧
    b * (Real.exp (-(k*b)) * tilted k T z) ≤
      (∫ x in z-b..z, tilted k T x) := by
  have hz : z ≤ z+b := by linarith
  have hz' : z-b ≤ z := by linarith
  have h₁ : ∀ x ∈ Icc z (z+b), tilted k T x ≤ Real.exp (k*b) * tilted k T z := by
    intro x hx
    unfold tilted
    rw [← mul_assoc, ← Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hx.2 hk]))
      (hm hx.1) (hn _) (Real.exp_pos _).le
  have h₂ : ∀ x ∈ Icc (z-b) z, Real.exp (-(k*b)) * tilted k T z ≤ tilted k T x := by
    intro x hx
    unfold tilted
    rw [← mul_assoc, ← Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hx.1 hk]))
      (hm hx.2) (hn _) (Real.exp_pos _).le
  have hfront := intervalIntegral.integral_mono_on hz hf intervalIntegrable_const h₁
  have hrear := intervalIntegral.integral_mono_on hz' intervalIntegrable_const hback h₂
  constructor
  · convert hfront using 1
    simp [intervalIntegral.integral_const]; ring
  · convert hrear using 1
    simp [intervalIntegral.integral_const]; ring
open Filter
open scoped Topology

theorem desmooth (k : ℝ) (hk : 0 ≤ k) (T : ℝ → ℝ)
    (hn : ∀ x, 0 ≤ T x) (hm : Antitone T) (C : ℝ)
    (hi : ∀ x y, IntervalIntegrable (tilted k T) volume x y)
    (hf : ∀ b > 0,
      Tendsto (fun z => (∫ x in z..z+b, tilted k T x) / b) atTop (𝓝 C))
    (hr : ∀ b > 0,
      Tendsto (fun z => (∫ x in z-b..z, tilted k T x) / b) atTop (𝓝 C)) :
    Tendsto (tilted k T) atTop (𝓝 C) := by
  have hcont (a : ℝ) : Tendsto (fun b : ℝ => Real.exp (a*b)*C) (𝓝[>] 0) (𝓝 C) := by
    have hc : Continuous (fun b : ℝ => Real.exp (a*b)*C) := by fun_prop
    convert (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds using 1
    simp
  have hmem : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro L hLC
    obtain ⟨b,hb,hbL⟩ := (hmem.and ((tendsto_order.1 (hcont (-k))).1 L hLC)).exists
    have hLim := (tendsto_const_nhds (x := Real.exp (-k*b))).mul (hf b hb)
    filter_upwards [(tendsto_order.1 hLim).1 L hbL] with z hz
    have h := (bounded_window k hk T hn hm z b hb.le (hi _ _) (hi _ _)).1
    have hdiv : (∫ x in z..z+b, tilted k T x) / b ≤ Real.exp (k*b) * tilted k T z :=
      (div_le_iff₀ hb).2 (by simpa only [mul_comm b] using h)
    have hh := mul_le_mul_of_nonneg_left hdiv (Real.exp_pos (-k*b)).le
    rw [← mul_assoc, ← Real.exp_add, show -k*b+k*b = 0 by ring, Real.exp_zero, one_mul] at hh
    exact hz.trans_le hh
  · intro L hCL
    obtain ⟨b,hb,hbL⟩ := (hmem.and ((tendsto_order.1 (hcont k)).2 L hCL)).exists
    have hLim := (tendsto_const_nhds (x := Real.exp (k*b))).mul (hr b hb)
    filter_upwards [(tendsto_order.1 hLim).2 L hbL] with z hz
    have h := (bounded_window k hk T hn hm z b hb.le (hi _ _) (hi _ _)).2
    have hdiv : Real.exp (-(k*b)) * tilted k T z ≤ (∫ x in z-b..z, tilted k T x) / b :=
      (le_div_iff₀ hb).2 (by simpa only [mul_comm b] using h)
    have hh := mul_le_mul_of_nonneg_left hdiv (Real.exp_pos (k*b)).le
    rw [← mul_assoc, ← Real.exp_add, show k*b + -(k*b) = 0 by ring, Real.exp_zero, one_mul] at hh
    exact hh.trans_lt hz
end ExcursionRenewalDesmoothing

namespace ExcursionRenewalDesmoothing
open Filter
open scoped Topology
theorem translated_window_DCT
    (U : Measure ℝ) (ψ : ℝ → ℝ) (hψ : Integrable ψ)
    (b B c : ℝ)
    (hwindow : ∀ z, Measurable (fun t : ℝ => (U (Ioc (z-t) (z+b-t))).toReal))
    (hbound : ∀ z t, (U (Ioc (z-t) (z+b-t))).toReal ≤ B)
    (htrans : ∀ t, Tendsto (fun z => (U (Ioc (z-t) (z+b-t))).toReal) atTop (𝓝 c)) :
    Tendsto (fun z => ∫ t, ψ t * (U (Ioc (z-t) (z+b-t))).toReal) atTop
      (𝓝 (c * (∫ t, ψ t))) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (l := atTop)
    (F := fun z t => ψ t * (U (Ioc (z-t) (z+b-t))).toReal)
    (f := fun t => c * ψ t)
    (fun t => B * |ψ t|)
    (Filter.Eventually.of_forall (fun z => hψ.aestronglyMeasurable.mul
      (hwindow z).aestronglyMeasurable))
    (Filter.Eventually.of_forall (fun z => Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hbound z t) (abs_nonneg _))))
    (hψ.abs.const_mul B)
    (Filter.Eventually.of_forall (fun t => by
      rw [mul_comm c]
      exact tendsto_const_nhds.mul (htrans t)))
  rw [integral_const_mul] at h
  exact h
end ExcursionRenewalDesmoothing

open MeasureTheory Set
open scoped ENNReal
namespace ExcursionConvolutionWindow

theorem translated_mass_measurable (U : Measure ℝ) [SFinite U] (z b : ℝ) :
    Measurable (fun t : ℝ => U (Ioc (z-t) (z+b-t))) := by
  let E : Set (ℝ × ℝ) := {p | p.1+p.2 ∈ Ioc z (z+b)}
  have he : MeasurableSet E := measurableSet_Ioc.preimage (measurable_fst.add measurable_snd)
  have h := measurable_measure_prodMk_left (ν := U) he
  convert h using 1
  funext t
  congr 1
  ext w
  change (z-t < w ∧ w ≤ z+b-t) ↔ (z < t+w ∧ t+w ≤ z+b)
  constructor <;> intro q <;> constructor <;> linarith [q.1, q.2]

theorem convolution_Ioc (U : Measure ℝ) [SFinite U] (ψ : ℝ → ℝ≥0∞)
    (hψ : Measurable ψ) (z b : ℝ) :
    (∫⁻ x in Ioc z (z+b), ∫⁻ w, ψ (x-w) ∂U) =
    ∫⁻ t, ψ t * U (Ioc (z-t) (z+b-t)) := by
  let f : ℝ → ℝ → ℝ≥0∞ := fun t w =>
    (Ioc z (z+b)).indicator (fun _ => ψ t) (t+w)
  let m : ℝ → ℝ → ℝ≥0∞ := fun x w => ψ (x-w)
  have hf : Measurable (Function.uncurry f) := by
    change Measurable (fun p : ℝ × ℝ =>
      (Ioc z (z+b)).indicator (fun _ => ψ p.1) (p.1+p.2))
    rw [show (fun p : ℝ × ℝ =>
      (Ioc z (z+b)).indicator (fun _ => ψ p.1) (p.1+p.2)) =
        ({p : ℝ × ℝ | p.1+p.2 ∈ Ioc z (z+b)}).indicator
          (fun p => ψ p.1) by
        funext p
        rfl]
    exact (hψ.comp measurable_fst).indicator
      (measurableSet_Ioc.preimage (measurable_fst.add measurable_snd))
  have hm : Measurable (Function.uncurry m) :=
    hψ.comp (measurable_fst.sub measurable_snd)
  calc
    _ = ∫⁻ w, (∫⁻ x in Ioc z (z+b), ψ (x-w)) ∂U :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ w, (∫⁻ t, f t w) ∂U := by
      apply lintegral_congr
      intro w
      rw [← lintegral_indicator measurableSet_Ioc]
      have h := (measurePreserving_add_right (volume : Measure ℝ) w).lintegral_comp_emb
        (MeasurableEquiv.addRight w).measurableEmbedding
        ((Ioc z (z+b)).indicator (fun x => ψ (x-w)))
      convert h.symm using 1
      apply lintegral_congr
      intro t
      by_cases ht : t+w ∈ Ioc z (z+b) <;> simp [f,ht]
    _ = ∫⁻ t, (∫⁻ w, f t w ∂U) :=
      (lintegral_lintegral_swap hf.aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro t
      have hEq : (fun w => f t w) = (Ioc (z-t) (z+b-t)).indicator (fun _ => ψ t) := by
        funext w
        have hm : t+w ∈ Ioc z (z+b) ↔ w ∈ Ioc (z-t) (z+b-t) := by
          constructor <;> intro q <;> constructor <;> linarith [q.1, q.2]
        simp only [f, indicator, hm]
      rw [hEq, lintegral_indicator_const measurableSet_Ioc]
end ExcursionConvolutionWindow

namespace ExcursionConvolutionWindow
open Filter
open scoped Topology

theorem bochner_window (U : Measure ℝ) [SFinite U]
    (ψ f : ℝ → ℝ) (hψ : Measurable ψ) (hiψ : Integrable ψ) (hf : Measurable f)
    (hψn : ∀ x, 0 ≤ ψ x) (hfn : ∀ x, 0 ≤ f x)
    (hconv : ∀ x, ENNReal.ofReal (f x) = ∫⁻ w, ENNReal.ofReal (ψ (x-w)) ∂U)
    (z b B : ℝ) (hfin : ∀ t, U (Ioc (z-t) (z+b-t)) ≠ ⊤)
    (hcap : ∀ t, (U (Ioc (z-t) (z+b-t))).toReal ≤ B) :
    IntegrableOn f (Ioc z (z+b)) ∧
    (∫ x in Ioc z (z+b), f x) =
       ∫ t, ψ t * (U (Ioc (z-t) (z+b-t))).toReal := by
  let g : ℝ → ℝ := fun t => ψ t * (U (Ioc (z-t) (z+b-t))).toReal
  have hgm : Measurable g := hψ.mul (translated_mass_measurable U z b).ennreal_toReal
  have hgn : 0 ≤ g := fun t => mul_nonneg (hψn t) ENNReal.toReal_nonneg
  have hgi : Integrable g := (hiψ.const_mul B).mono' hgm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgn t), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hcap t) (hψn t)))
  have heq : (∫⁻ x in Ioc z (z+b), ENNReal.ofReal (f x)) =
      ENNReal.ofReal (∫ t, g t) := by
    calc
      _ = ∫⁻ x in Ioc z (z+b), ∫⁻ w, ENNReal.ofReal (ψ (x-w)) ∂U :=
        lintegral_congr (fun x => hconv x)
      _ = ∫⁻ t, ENNReal.ofReal (g t) := by
        rw [convolution_Ioc U _ hψ.ennreal_ofReal]
        apply lintegral_congr
        intro t
        unfold g
        rw [ENNReal.ofReal_mul (hψn t), ENNReal.ofReal_toReal (hfin t)]
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hgn)).symm
  have hi : IntegrableOn f (Ioc z (z+b)) :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall hfn)).mpr (heq ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hfn) hf.aestronglyMeasurable,
    heq, ENNReal.toReal_ofReal (integral_nonneg hgn)]

end ExcursionConvolutionWindow

namespace ExcursionConvolutionWindow
open Filter ExcursionRenewalDesmoothing
open scoped Topology

theorem renewal_tail_from_translated_windows (U : Measure ℝ) [SFinite U]
    (ψ T : ℝ → ℝ) (hψ : Measurable ψ) (hiψ : Integrable ψ)
    (hψn : ∀ x, 0 ≤ ψ x) (hTm : Measurable T)
    (hTn : ∀ x, 0 ≤ T x) (hTmono : Antitone T)
    {k : ℝ} (hk : 0 ≤ k) (c : ℝ)
    (hconv : ∀ x, ENNReal.ofReal (tilted k T x) =
      ∫⁻ w, ENNReal.ofReal (ψ (x-w)) ∂U)
    (hfinite : ∀ z b : ℝ, U (Ioc z (z+b)) ≠ ⊤)
    (hwindow : ∀ b > 0, ∃ B : ℝ, ∀ z, (U (Ioc z (z+b))).toReal ≤ B)
    (htrans : ∀ b > 0,
      Tendsto (fun z => (U (Ioc z (z+b))).toReal) atTop (𝓝 (b*c))) :
    Tendsto (tilted k T) atTop (𝓝 (c * ∫ x, ψ x)) := by
  have hfm : Measurable (tilted k T) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hTm
  have hfn : ∀ x, 0 ≤ tilted k T x := fun x => mul_nonneg (Real.exp_pos _).le (hTn x)
  have hshift (t : ℝ) : Tendsto (fun z : ℝ => z-t) atTop atTop := by
    refine tendsto_atTop.2 (fun M => ?_)
    filter_upwards [eventually_ge_atTop (M+t)] with z hz
    linarith
  have hw (z b : ℝ) (hb : 0 < b) :
      IntervalIntegrable (tilted k T) volume z (z+b) ∧
      (∫ x in z..z+b, tilted k T x) =
        ∫ t, ψ t * (U (Ioc (z-t) (z+b-t))).toReal := by
    obtain ⟨B,hB⟩ := hwindow b hb
    have hf' (t : ℝ) : U (Ioc (z-t) (z+b-t)) ≠ ⊤ := by
      convert hfinite (z-t) b using 3; ring
    have hB' (t : ℝ) : (U (Ioc (z-t) (z+b-t))).toReal ≤ B := by
      convert hB (z-t) using 4; ring
    obtain ⟨hI,hEq⟩ := bochner_window U ψ (tilted k T) hψ hiψ hfm hψn hfn
      hconv z b B hf' hB'
    have hz : z ≤ z+b := by linarith
    exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hz).2 hI,
      (intervalIntegral.integral_of_le hz).trans hEq⟩
  have hI (x y : ℝ) : IntervalIntegrable (tilted k T) volume x y := by
    rcases lt_trichotomy x y with h | rfl | h
    · convert (hw x (y-x) (sub_pos.mpr h)).1 using 1; ring
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le le_rfl).2 (by simp)
    · symm
      convert (hw y (x-y) (sub_pos.mpr h)).1 using 1; ring
  have hF (b : ℝ) (hb : 0 < b) :
      Tendsto (fun z => (∫ x in z..z+b, tilted k T x) / b) atTop
        (𝓝 (c * ∫ x, ψ x)) := by
    obtain ⟨B,hB⟩ := hwindow b hb
    have hD := translated_window_DCT U ψ hiψ b B (b*c)
      (fun z => (translated_mass_measurable U z b).ennreal_toReal)
      (fun z t => by convert hB (z-t) using 4; ring)
      (fun t => by
        convert (htrans b hb).comp (hshift t) using 1
        funext z
        simp only [Function.comp_apply]
        congr 4; ring)
    have hh := hD.div_const b
    have hval : (b*c*(∫ x, ψ x))/b = c*(∫ x, ψ x) := by field_simp [hb.ne']
    rw [hval] at hh
    exact hh.congr' (Filter.Eventually.of_forall (fun z => congrArg (· / b) (hw z b hb).2.symm))
  apply desmooth k hk T hTn hTmono _ hI hF
  intro b hb
  have hh := (hF b hb).comp (hshift b)
  apply hh.congr'
  filter_upwards with z
  change ((∫ x in z-b..z-b+b, tilted k T x)/b) = _
  rw [sub_add_cancel]

end ExcursionConvolutionWindow
