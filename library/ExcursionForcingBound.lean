module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace ExcursionForcingBound

theorem power_layercake {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (Y : Ω → ℝ) (hm : Measurable Y) (hn : ∀ᵐ x ∂ρ, 0 ≤ Y x)
    {q : ℝ} (hq : 0 < q) :
    (∫⁻ x, ENNReal.ofReal (Y x ^ q) ∂ρ) =
      ENNReal.ofReal q * ∫⁻ r in Ioi 0, ρ {x | r < Y x} * ENNReal.ofReal (r^(q-1)) := by
  have hp : -1 < q-1 := by linarith
  have hi (x : ℝ) : (∫ r in 0..x, r^(q-1)) = x^q/q := by
    rw [integral_rpow (Or.inl hp)]
    simp [Real.zero_rpow hq.ne']
  have gnn : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ r^(q-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact Real.rpow_nonneg hr.le _
  rw [← lintegral_comp_eq_lintegral_meas_lt_mul ρ hn hm.aemeasurable
    (fun _ _ => intervalIntegral.intervalIntegrable_rpow' hp) gnn]
  simp_rw [hi]
  rw [← lintegral_const_mul'' _ (((hm.pow_const q).div_const q).ennreal_ofReal.aemeasurable)]
  simp_rw [← ENNReal.ofReal_mul hq.le, mul_div_cancel₀ _ hq.ne']

theorem power_interval {q a b : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫⁻ r in Ioc a b, ENNReal.ofReal (r^(q-1))) = ENNReal.ofReal ((b^q-a^q)/q) := by
  have hq' : -1 < q-1 := by linarith
  have hi : IntervalIntegrable (fun r : ℝ => r^(q-1)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' hq'
  have hnn : ∀ᵐ r ∂volume.restrict (Ioc a b), 0 ≤ r^(q-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact Real.rpow_nonneg (ha.trans hr.1.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.1) hnn, ← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inl hq'), show q-1+1 = q by ring]

theorem power_tail_integral {q : ℝ} (hq : q < 0) :
    (∫⁻ r in Ioi (1:ℝ), ENNReal.ofReal (r^(q-1))) = ENNReal.ofReal (-1/q) := by
  have hq' : q-1 < -1 := by linarith
  have hnn : ∀ᵐ r ∂volume.restrict (Ioi (1:ℝ)), 0 ≤ r^(q-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact Real.rpow_nonneg (zero_le_one.trans hr.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hq' zero_lt_one) hnn,
    integral_Ioi_rpow_of_lt hq' zero_lt_one, show q-1+1 = q by ring, Real.one_rpow]

theorem split_Ioi (f : ℝ → ℝ≥0∞) {a b : ℝ} (hab : a ≤ b) :
    (∫⁻ r in Ioi a, f r) = (∫⁻ r in Ioc a b, f r) + (∫⁻ r in Ioi b, f r) := by
  have he : Ioc a b ∪ Ioi b = Ioi a := by
    ext r
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hab.trans_lt h
    · intro h
      rcases le_or_gt r b with hr|hr
      · exact Or.inl ⟨h,hr⟩
      · exact Or.inr hr
  have hd : Disjoint (Ioc a b) (Ioi b) := disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  rw [← he, lintegral_union measurableSet_Ioi hd]

end ExcursionForcingBound

namespace ExcursionForcingBound

theorem weighted_tail {ρ : Measure ℝ} {r q κ K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (h : ρ (Ioi r) ≤ ENNReal.ofReal (K*r^(-κ))) :
    ρ (Ioi r) * ENNReal.ofReal (r^(q-1)) ≤
      ENNReal.ofReal K * ENNReal.ofReal (r^(q-κ-1)) := by
  apply (mul_le_mul_left h _).trans
  rw [← ENNReal.ofReal_mul (mul_nonneg hK (Real.rpow_nonneg hr.le _)),
    ← ENNReal.ofReal_mul hK, mul_assoc, ← Real.rpow_add hr, show -κ+(q-1) = q-κ-1 by ring]

theorem cap_bound (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hn : ∀ᵐ x ∂ρ, 0 ≤ x) {q κ K : ℝ}
    (hκ : 0 < κ) (hq : κ < q) (hK : 0 ≤ K)
    (h : ∀ r > 0, ρ (Ioi r) ≤ ENNReal.ofReal (K*r^(-κ))) :
    (∫⁻ x, ENNReal.ofReal ((min x 1)^q) ∂ρ) ≤
      ENNReal.ofReal (K*q/(q-κ)) := by
  have hq0 := hκ.trans hq
  have hqκ := sub_pos.mpr hq
  let Y := fun x : ℝ => min x 1
  have hy : Measurable Y := measurable_id.min measurable_const
  have hyn : ∀ᵐ x ∂ρ, 0 ≤ Y x := hn.mono fun _ hx => le_min hx zero_le_one
  rw [power_layercake ρ Y hy hyn hq0, split_Ioi _ zero_le_one]
  have hmid : (∫⁻ r in Ioc (0:ℝ) 1, ρ {x | r < Y x} * ENNReal.ofReal (r^(q-1))) ≤
      ENNReal.ofReal ((K)/(q-κ)) := by
    have ha (r : ℝ) : {x | r < Y x} ⊆ Ioi r := fun _ hx => (lt_min_iff.mp (show r < min _ 1 from hx)).1
    calc
      _ ≤ ∫⁻ r in Ioc (0:ℝ) 1, ENNReal.ofReal (K) * ENNReal.ofReal (r^(q-κ-1)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact (mul_le_mul_left (measure_mono (ha r)) _).trans
          (weighted_tail hr.1 hK (h r hr.1))
      _ = ENNReal.ofReal (K) * ENNReal.ofReal ((1^ (q-κ) - (0:ℝ)^(q-κ))/(q-κ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, power_interval hqκ le_rfl zero_le_one]
      _ ≤ _ := by rw [← ENNReal.ofReal_mul hK, Real.one_rpow, Real.zero_rpow hqκ.ne', sub_zero, ← mul_div_assoc, mul_one]
  have hafter : (∫⁻ r in Ioi (1:ℝ), ρ {x | r < Y x} * ENNReal.ofReal (r^(q-1))) = 0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have he : {x | r < Y x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => not_lt_of_ge hr.le ((lt_min_iff.mp (show r < min x 1 from hx)).2)
    simp [he]
  rw [hafter, add_zero]
  apply (mul_le_mul_right hmid _).trans
  rw [← ENNReal.ofReal_mul hq0.le]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

theorem high_bound (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {p κ K : ℝ} (hp : 0 < p) (hpk : p < κ) (hK : 0 ≤ K)
    (h : ∀ r > 0, ρ (Ioi r) ≤ ENNReal.ofReal ((K)*r^(-κ))) :
    (∫⁻ x, ENNReal.ofReal ((if 1 < x then x else 0)^p) ∂ρ) ≤
      ENNReal.ofReal (K*(1+p/(κ-p))) := by
  let Y := fun x : ℝ => if 1 < x then x else 0
  have hy : Measurable Y := measurable_id.ite measurableSet_Ioi measurable_const
  have hnY : ∀ x : ℝ, 0 ≤ Y x := fun x => by
    by_cases hx : 1 < x
    · rw [show Y x = x from ite_eq_left hx]
      exact zero_le_one.trans hx.le
    · rw [show Y x = 0 from ite_eq_right hx]
  rw [power_layercake ρ Y hy (ae_of_all _ hnY) hp, split_Ioi _ zero_le_one]
  have hsplit (r : ℝ) (hr : 0 < r) :
      {x | r < Y x} = Ioi (max 1 r) := by
    ext x
    by_cases hx : 1 < x
    · simp [Y, hx, max_lt_iff]
    · simp [Y, hx, max_lt_iff, not_lt_of_ge hr.le]
  have hb : (∫⁻ r in Ioc (0:ℝ) 1, ρ {x | r < Y x} * ENNReal.ofReal (r^(p-1))) ≤
      ENNReal.ofReal ((K)/p) := by
    calc
      _ ≤ ∫⁻ r in Ioc (0:ℝ) 1, ENNReal.ofReal (K) * ENNReal.ofReal (r^(p-1)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [hsplit r hr.1, max_eq_left hr.2]
        exact mul_le_mul_left (by simpa [Real.one_rpow] using h 1 zero_lt_one) _
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, power_interval hp le_rfl zero_le_one,
          Real.one_rpow, Real.zero_rpow hp.ne', sub_zero, ← ENNReal.ofReal_mul hK, ← mul_div_assoc, mul_one]
  have ha : (∫⁻ r in Ioi (1:ℝ), ρ {x | r < Y x} * ENNReal.ofReal (r^(p-1))) ≤
      ENNReal.ofReal ((K)/(κ-p)) := by
    calc
      _ ≤ ∫⁻ r in Ioi (1:ℝ), ENNReal.ofReal (K) * ENNReal.ofReal (r^(p-κ-1)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        rw [hsplit r (zero_lt_one.trans hr), max_eq_right hr.le]
        exact weighted_tail (zero_lt_one.trans hr) hK (h r (zero_lt_one.trans hr))
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, power_tail_integral (sub_neg.mpr hpk),
          ← ENNReal.ofReal_mul hK]
        apply congrArg ENNReal.ofReal
        rw [show p-κ = -(κ-p) by ring, div_neg, neg_div, neg_neg, ← mul_div_assoc, mul_one]
  apply (mul_le_mul_right (add_le_add hb ha) _).trans
  rw [mul_add, ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_add]
  · apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    field_simp
  · positivity
  · positivity

end ExcursionForcingBound

namespace ExcursionForcingBound

theorem deterministic_envelope {t x p : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : 0 ≤ x) (hp : 0 ≤ p) :
    ((t+x)*min x 1)^p ≤
      (2:ℝ)^p * (t^(2*p) + (min x 1)^(2*p) + (if 1 < x then x else 0)^p) := by
  have hl : 0 ≤ (t+x)*min x 1 := mul_nonneg (add_nonneg ht hx) (le_min hx zero_le_one)
  by_cases hxt : x ≤ t
  · have H : (t+x)*min x 1 ≤ 2*t^2 := by
      rw [min_eq_left (hxt.trans ht1)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hxt) hx, mul_nonneg ht (sub_nonneg.mpr hxt)]
    calc
      _ ≤ (2*t^2)^p := Real.rpow_le_rpow hl H hp
      _ = (2:ℝ)^p * t^(2*p) := by rw [Real.mul_rpow (by norm_num) (sq_nonneg _), Real.rpow_mul ht, Real.rpow_two]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_trans (le_add_of_nonneg_right (Real.rpow_nonneg (le_min hx zero_le_one) _))
          (le_add_of_nonneg_right (Real.rpow_nonneg (by split <;> positivity) _))
  · have htx : t ≤ x := (lt_of_not_ge hxt).le
    by_cases hx1 : 1 < x
    · have H : (t+x)*min x 1 ≤ 2*x := by rw [min_eq_right hx1.le, mul_one]; linarith
      calc
        _ ≤ (2*x)^p := Real.rpow_le_rpow hl H hp
        _ = (2:ℝ)^p*x^p := Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hx
        _ ≤ _ := by
          rw [ite_eq_left hx1]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
            (add_nonneg (Real.rpow_nonneg ht _) (Real.rpow_nonneg (le_min hx zero_le_one) _))) (by positivity)
    · have hx1' : x ≤ 1 := le_of_not_gt hx1
      have H : (t+x)*min x 1 ≤ 2*x^2 := by
        rw [min_eq_left hx1']
        nlinarith [mul_nonneg hx (sub_nonneg.mpr htx)]
      calc
        _ ≤ (2*x^2)^p := Real.rpow_le_rpow hl H hp
        _ = (2:ℝ)^p * x^(2*p) := by rw [Real.mul_rpow (by norm_num) (sq_nonneg _), Real.rpow_mul hx, Real.rpow_two]
        _ ≤ _ := by
          rw [min_eq_left hx1']
          exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (Real.rpow_nonneg ht _)).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg (by split <;> positivity) _))) (by positivity)

theorem integrated_envelope {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (X U : Ω → ℝ) (hU : Measurable U)
    {t p κ K : ℝ} (ht : 0<t) (ht1 : t≤1) (hp : 0<p) (hpk : p<κ) (hkq : κ<2*p)
    (hK : 0≤K) (hn : ∀ᵐ x ∂ρ, 0≤U x) (hle : ∀ᵐ x ∂ρ, U x≤t*X x)
    (hTail : ∀ r>0, ρ {x | r<X x} ≤ ENNReal.ofReal (K*r^(-κ))) :
    Integrable (fun x => ((t+U x)*min (U x) 1)^p) ρ ∧
    (∫ x, ((t+U x)*min (U x) 1)^p ∂ρ) ≤
       ((2:ℝ)^p*(1+K*((2*p)/(2*p-κ)+1+p/(κ-p))))*t^κ := by
  let ν := Measure.map U ρ
  have : IsProbabilityMeasure ν := by
    constructor
    rw [Measure.map_apply hU MeasurableSet.univ, preimage_univ, measure_univ]
  have hnν : ∀ᵐ x ∂ν, 0 ≤ x :=
    (ae_map_iff hU.aemeasurable measurableSet_Ici).2 hn
  let m := K*t^κ
  have hm0 : 0 ≤ m := mul_nonneg hK (Real.rpow_nonneg ht.le _)
  have hTailν (r : ℝ) (hr : 0 < r) : ν (Ioi r) ≤ ENNReal.ofReal (m*r^(-κ)) := by
    rw [Measure.map_apply hU measurableSet_Ioi]
    apply (measure_mono_ae (μ := ρ) (s := U ⁻¹' Ioi r) (t := {x | r/t < X x}) ?_).trans
    · have hh := hTail (r/t) (div_pos hr ht)
      rw [Real.div_rpow hr.le ht.le, Real.rpow_neg ht.le, div_inv_eq_mul] at hh
      simpa only [m, mul_assoc, mul_comm (r^(-κ)) (t^κ)] using hh
    · filter_upwards [hle] with x hx hx'
      exact (div_lt_iff₀ ht).2 ((mem_Ioi.mp hx').trans_le hx |>.trans_eq (mul_comm _ _))
  let a : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((min x 1)^(2*p))
  let b : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((if 1 < x then x else 0)^p)
  let e : Ω → ℝ := fun x => ((t+U x)*min (U x) 1)^p
  have haM : Measurable a := ((measurable_id.min measurable_const).pow_const _).ennreal_ofReal
  have hbM : Measurable b :=
    (((measurable_id.ite measurableSet_Ioi measurable_const : Measurable (fun x : ℝ => if 1<x then x else 0))).pow_const _).ennreal_ofReal
  have ha : (∫⁻ x, a (U x) ∂ρ) ≤ ENNReal.ofReal (m*(2*p)/(2*p-κ)) := by
    have h := cap_bound ν hnν (hp.trans hpk) hkq hm0 hTailν
    rwa [lintegral_map haM hU] at h
  have hb : (∫⁻ x, b (U x) ∂ρ) ≤ ENNReal.ofReal (m*(1+p/(κ-p))) := by
    have h := high_bound ν hp hpk hm0 hTailν
    rwa [lintegral_map hbM hU] at h
  have heM : Measurable e := ((measurable_const.add hU).mul (hU.min measurable_const)).pow_const _
  have heN : ∀ᵐ x ∂ρ, 0 ≤ e x := hn.mono fun x hx =>
    Real.rpow_nonneg (mul_nonneg (add_nonneg ht.le hx) (le_min hx zero_le_one)) _
  let c := (2:ℝ)^p
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hqκ : 0 < 2*p-κ := sub_pos.mpr hkq
  have hκp : 0 < κ-p := sub_pos.mpr hpk
  let B := ((2:ℝ)^p*(1+K*((2*p)/(2*p-κ)+1+p/(κ-p))))*t^κ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbound : (∫⁻ x, ENNReal.ofReal (e x) ∂ρ) ≤ ENNReal.ofReal B := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal c * (ENNReal.ofReal (t^(2*p)) + a (U x) + b (U x)) ∂ρ := by
        apply lintegral_mono_ae
        filter_upwards [hn] with x hx
        unfold a b e
        rw [← ENNReal.ofReal_add (by positivity) (Real.rpow_nonneg (le_min hx zero_le_one) _),
          ← ENNReal.ofReal_add (by positivity) (Real.rpow_nonneg (by split <;> positivity) _),
          ← ENNReal.ofReal_mul hc]
        exact ENNReal.ofReal_le_ofReal (deterministic_envelope ht.le ht1 hx hp.le)
      _ = ENNReal.ofReal c * (ENNReal.ofReal (t^(2*p)) + (∫⁻ x, a (U x) ∂ρ) + ∫⁻ x, b (U x) ∂ρ) := by
        have hC : Measurable (fun _ : Ω => ENNReal.ofReal (t^(2*p))) := measurable_const
        have hCa : Measurable (fun x : Ω => ENNReal.ofReal (t^(2*p)) + a (U x)) := hC.add (haM.comp hU)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left hCa, lintegral_add_left hC, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (t^κ) + ENNReal.ofReal (m*(2*p)/(2*p-κ)) +
          ENNReal.ofReal (m*(1+p/(κ-p)))) := by
        exact mul_le_mul_right (add_le_add (add_le_add
          (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge ht ht1 hkq.le)) ha) hb) _
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hc]
        congr 1
        dsimp [B,c,m]
        ring
  have hI : Integrable e ρ :=
    ⟨heM.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal heN).2 (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI, ?_⟩
  change (∫ x, e x ∂ρ) ≤ B
  rw [integral_eq_lintegral_of_nonneg_ae heN heM.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hB)

end ExcursionForcingBound
