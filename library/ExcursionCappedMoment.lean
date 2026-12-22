module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ENNReal
namespace ExcursionCappedMoment

theorem cap_layercake {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (X : Ω → ℝ) (hX : Measurable X) (hn : ∀ᵐ x ∂ρ, 0 ≤ X x)
    {r : ℝ} (hr : 0 ≤ r) :
    (∫ x, min (X x) r ∂ρ) = ∫ y in 0..r, (ρ {x | y < X x}).toReal := by
  have hnn : ∀ᵐ x ∂ρ, 0 ≤ min (X x) r := hn.mono fun x hx => le_min hx hr
  have hI : Integrable (fun x => min (X x) r) ρ :=
    Integrable.of_bound (hX.min measurable_const).aestronglyMeasurable r
      (hn.mono fun x hx => by rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hr)]; exact min_le_right _ _)
  rw [hI.integral_eq_integral_meas_lt hnn, integral_of_le hr, ← restrict_Ioo_eq_restrict_Ioc]
  have e : (∫ y in Ioi (0:ℝ), (Ioo 0 r).indicator
      (fun y => (ρ {x | y < X x}).toReal) y) =
      ∫ y in Ioo (0:ℝ) r, (ρ {x | y < X x}).toReal := by
    rw [MeasureTheory.integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    exact congrArg (fun s => ∫ y in s, (ρ {x | y < X x}).toReal)
      (inter_eq_left.mpr (fun _ h => h.1))
  rw [← e]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  by_cases hyr : y < r
  · rw [indicator_of_mem (show y ∈ Ioo 0 r from ⟨hy,hyr⟩), show {x | y < min (X x) r} = {x | y < X x} by ext x; simp [lt_min_iff,hyr]]
    rfl
  · rw [indicator_of_notMem (show y ∉ Ioo 0 r from fun h => hyr h.2)]
    have he : {x | y < min (X x) r} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hyr ((lt_min_iff.mp hx).2))
    rw [he, measureReal_empty]

theorem log_average (g : ℝ → ℝ) (hI : ∀ a b, IntervalIntegrable g volume a b)
    (C : ℝ) (hlim : Tendsto (fun x => x * g x) atTop (𝓝 C)) :
    Tendsto (fun r => (∫ x in 0..r, g x) / Real.log r) atTop (𝓝 C) := by
  have bounds (ε : ℝ) (he : 0 < ε) :
      ∃ R : ℝ, 1 < R ∧ ∀ x ≥ R, (C-ε)*x⁻¹ ≤ g x ∧ g x ≤ (C+ε)*x⁻¹ := by
    have hh : ∀ᶠ x : ℝ in atTop, C-ε < x * g x ∧ x * g x < C+ε :=
      ((tendsto_order.1 hlim).1 _ (by linarith)).and ((tendsto_order.1 hlim).2 _ (by linarith))
    rcases eventually_atTop.1 hh with ⟨R,hR⟩
    refine ⟨max R 2, (by have := le_max_right R (2:ℝ); linarith), fun x hx => ?_⟩
    have h := hR x ((le_max_left _ _).trans hx)
    have hxp : 0 < x := by have hh := le_max_right R (2:ℝ); linarith
    constructor
    · rw [← div_eq_mul_inv, div_le_iff₀ hxp, mul_comm]
      exact h.1.le
    · rw [← div_eq_mul_inv, le_div_iff₀ hxp, mul_comm]
      exact h.2.le
  have sandwich (R : ℝ) (hR : 1 < R) (a : ℝ) :
      Tendsto (fun r => ((∫ x in 0..R, g x) + a * Real.log (r/R))/Real.log r) atTop (𝓝 a) := by
    have h0 : Tendsto (fun r : ℝ => (Real.log r)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have hh := (tendsto_const_nhds (x := a)).add
      (h0.const_mul ((∫ x in 0..R, g x) - a*Real.log R))
    rw [mul_zero, add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    have hrp : 0 < r := zero_lt_one.trans hr
    have hp : 0 < R := zero_lt_one.trans hR
    have hl : Real.log r ≠ 0 := (Real.log_pos hr).ne'
    rw [Real.log_div hrp.ne' hp.ne']
    field_simp
    ring
  have comp_integral (a R r : ℝ) (hR : 0 < R) (hrr : R ≤ r) :
      (∫ x in R..r, a*x⁻¹) = a*Real.log (r/R) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hR (hR.trans_le hrr)]
  have compI (a R r : ℝ) (hR : 0 < R) (hrr : R ≤ r) :
      IntervalIntegrable (fun x : ℝ => a*x⁻¹) volume R r := by
    exact ((continuousOn_inv₀.mono (show Set.uIcc R r ⊆ {x : ℝ | x ≠ 0} from
      by rw [uIcc_of_le hrr]; exact fun x hx => (hR.trans_le hx.1).ne')).intervalIntegrable).const_mul a
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro L hL
    let ε := (C-L)/2
    obtain ⟨R,hR,hbounds⟩ := bounds ε (by dsimp [ε]; linarith)
    have hsl := (tendsto_order.1 (sandwich R hR (C-ε))).1 L (by dsimp [ε]; linarith)
    filter_upwards [hsl,eventually_ge_atTop R] with r hl hr
    apply hl.trans_le
    have hr1 := hR.trans_le hr
    apply (div_le_div_iff_of_pos_right (Real.log_pos hr1)).2
    rw [← comp_integral _ _ _ (zero_lt_one.trans hR) hr, ← integral_add_adjacent_intervals (hI 0 R) (hI R r)]
    exact add_le_add_right (integral_mono_on hr (compI _ _ _ (zero_lt_one.trans hR) hr)
      (hI R r) (fun x hx => (hbounds x hx.1).1)) _
  · intro L hL
    let ε := (L-C)/2
    obtain ⟨R,hR,hbounds⟩ := bounds ε (by dsimp [ε]; linarith)
    have hsl := (tendsto_order.1 (sandwich R hR (C+ε))).2 L (by dsimp [ε]; linarith)
    filter_upwards [hsl,eventually_ge_atTop R] with r hl hr
    apply lt_of_le_of_lt _ hl
    have hr1 := hR.trans_le hr
    apply (div_le_div_iff_of_pos_right (Real.log_pos hr1)).2
    rw [← comp_integral _ _ _ (zero_lt_one.trans hR) hr, ← integral_add_adjacent_intervals (hI 0 R) (hI R r)]
    exact add_le_add_right (integral_mono_on hr (hI R r) (compI _ _ _ (zero_lt_one.trans hR) hr)
      (fun x hx => (hbounds x hx.1).2)) _

theorem rpow_at_top {p : ℝ} (hp : 0 < p) : Tendsto (fun r : ℝ => r^p) atTop atTop := by
  refine tendsto_atTop.2 fun L => ?_
  let M := max L 0
  filter_upwards [eventually_ge_atTop (M^(p⁻¹))] with r hr
  have hM : 0 ≤ M := le_max_right _ _
  have hc := (Real.rpow_le_rpow (Real.rpow_nonneg hM _) hr hp.le)
  rw [Real.rpow_inv_rpow hM hp.ne'] at hc
  exact (le_max_left L 0).trans hc

theorem cap_power_log {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (X : Ω → ℝ) (hX : Measurable X) (hn : ∀ᵐ x ∂ρ, 0 ≤ X x)
    {κ C : ℝ} (hk : 0 < κ)
    (ht : Tendsto (fun r => r^κ * (ρ {x | r < X x}).toReal) atTop (𝓝 C)) :
    Tendsto (fun r => (∫ x, min (X x ^ κ) (r^κ) ∂ρ) / Real.log r) atTop (𝓝 (κ*C)) := by
  let Y := fun x => X x ^ κ
  let g := fun v : ℝ => (ρ {x | v < Y x}).toReal
  have hY : Measurable Y := hX.pow_const κ
  have hYn : ∀ᵐ x ∂ρ, 0 ≤ Y x := hn.mono fun x hx => Real.rpow_nonneg hx _
  have hAnt : Antitone g := fun _ _ hv => ENNReal.toReal_mono (measure_ne_top ρ _)
    (measure_mono fun _ hx => lt_of_le_of_lt hv hx)
  have hp := ht.comp (rpow_at_top (inv_pos.mpr hk))
  have htp : Tendsto (fun v => v*g v) atTop (𝓝 C) := by
    apply hp.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
    have hset : ρ {x | v^(κ⁻¹) < X x} = ρ {x | v < Y x} := by
      apply measure_congr
      filter_upwards [hn] with x hx
      change v^(κ⁻¹) < X x ↔ v < X x ^ κ
      rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hv.le _) hx hk, Real.rpow_inv_rpow hv.le hk.ne']
    change (v^(κ⁻¹))^κ * (ρ {x | v^(κ⁻¹) < X x}).toReal = _
    rw [Real.rpow_inv_rpow hv.le hk.ne', hset]
  have hl := log_average g (fun _ _ => hAnt.intervalIntegrable) C htp
  have h := (hl.comp (rpow_at_top hk)).const_mul κ
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  have hr0 := zero_lt_one.trans hr
  change κ * ((∫ y in 0..r^κ, g y) / Real.log (r^κ)) = _
  rw [← cap_layercake ρ Y hY hYn (Real.rpow_nonneg hr0.le _), Real.log_rpow hr0]
  field_simp [hk.ne', (Real.log_pos hr).ne']
  rfl

theorem cap_power_small_t {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (X : Ω → ℝ) (hX : Measurable X) (hn : ∀ᵐ x ∂ρ, 0 ≤ X x)
    {κ C : ℝ} (hk : 0 < κ)
    (ht : Tendsto (fun r => r^κ * (ρ {x | r < X x}).toReal) atTop (𝓝 C)) :
    Tendsto (fun t => (∫ x, min ((t * X x)^κ) 1 ∂ρ) /
      (t^κ * Real.log t⁻¹)) (𝓝[>] 0) (𝓝 (κ*C)) := by
  have h := (cap_power_log ρ X hX hn hk ht).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), eventually_lt_nhds (show (0:ℝ) < 1 by norm_num) |>.filter_mono nhdsWithin_le_nhds] with t ht0 ht1
  have htpos : 0 < t := ht0
  have hp : 0 < t^κ := Real.rpow_pos_of_pos htpos _
  have hpoint : ∀ᵐ x ∂ρ, min ((t * X x)^κ) 1 = t^κ * min (X x ^ κ) (t⁻¹ ^ κ) := by
    filter_upwards [hn] with x hx
    rw [Real.mul_rpow htpos.le hx, mul_min_of_nonneg _ _ hp.le, Real.inv_rpow htpos.le, mul_inv_cancel₀ hp.ne']
  have hI := MeasureTheory.integral_congr_ae hpoint
  change (∫ x, min (X x ^ κ) (t⁻¹ ^ κ) ∂ρ) / Real.log t⁻¹ = _
  rw [hI, MeasureTheory.integral_const_mul]
  have hlog : Real.log t⁻¹ ≠ 0 := (Real.log_pos ((one_lt_inv₀ htpos).2 ht1)).ne'
  field_simp [hp.ne', hlog]

end ExcursionCappedMoment
