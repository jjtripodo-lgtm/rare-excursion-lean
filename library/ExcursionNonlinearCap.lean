module

public import ExcursionCappedMoment
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory
namespace ExcursionNonlinearCap

noncomputable def clip (x : ℝ) := min x 1

theorem clip_sub {x y : ℝ} (h : y ≤ x) :
    0 ≤ clip x-clip y ∧ clip x-clip y ≤ x-y := by
  unfold clip
  constructor
  · exact sub_nonneg.mpr (min_le_min_right _ h)
  · rcases le_total x 1 with hx | hx
    · simp [min_eq_left hx, min_eq_left (h.trans hx)]
    · rw [min_eq_right hx]
      rcases le_total y 1 with hy | hy
      · rw [min_eq_left hy]; linarith
      · rw [min_eq_right hy]; linarith

theorem cap_young {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (k : ℕ)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    clip x ^ k - clip y ^ k ≤
      (k : ℝ) * ((x-y)^p / p + clip x ^ ((k-1 : ℕ) * q) / q) := by
  obtain ⟨hD,hD'⟩ := clip_sub hyx
  have hxN : 0 ≤ clip x := le_min (hy.trans hyx) zero_le_one
  have hyN : 0 ≤ clip y := le_min hy zero_le_one
  have hxy : clip y ≤ clip x := sub_nonneg.mp hD
  have hd : 0 ≤ clip x ^ k - clip y ^ k := sub_nonneg.mpr (pow_le_pow_left₀ hyN hxy _)
  have h₁ := abs_pow_sub_pow_le (α := ℝ) (a := clip x) (b := clip y) (n := k)
  rw [abs_of_nonneg hd, abs_of_nonneg hD, abs_of_nonneg hxN, abs_of_nonneg hyN,
    max_eq_left hxy] at h₁
  have h₂ := Real.young_inequality_of_nonneg hD (pow_nonneg hxN (k-1)) hpq
  rw [← Real.rpow_natCast, ← Real.rpow_mul hxN] at h₂
  have h₃ := Real.rpow_le_rpow hD hD' hpq.nonneg
  have h₄ := div_le_div_of_nonneg_right h₃ hpq.nonneg
  have h₅ := mul_le_mul_of_nonneg_left (h₂.trans (add_le_add_left h₄ _))
    (Nat.cast_nonneg k)
  exact h₁.trans (by simpa only [Real.rpow_natCast, mul_left_comm, mul_comm, mul_assoc] using h₅)

theorem cap_small_p {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (k : ℕ)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    clip x ^ k - clip y ^ k ≤ (k : ℝ) * (x-y)^p := by
  obtain ⟨hD,hD'⟩ := clip_sub hyx
  have hxN : 0 ≤ clip x := le_min (hy.trans hyx) zero_le_one
  have hyN : 0 ≤ clip y := le_min hy zero_le_one
  have hxy : clip y ≤ clip x := sub_nonneg.mp hD
  have hx1 : clip x ≤ 1 := min_le_right _ _
  have hD1 : clip x-clip y ≤ 1 := by linarith
  have hd : 0 ≤ clip x ^ k - clip y ^ k := sub_nonneg.mpr (pow_le_pow_left₀ hyN hxy _)
  have h₁ := abs_pow_sub_pow_le (α := ℝ) (a := clip x) (b := clip y) (n := k)
  rw [abs_of_nonneg hd, abs_of_nonneg hD, abs_of_nonneg hxN, abs_of_nonneg hyN,
    max_eq_left hxy] at h₁
  have h₂ : clip x-clip y ≤ (clip x-clip y)^p := by
    conv_lhs => rw [← Real.rpow_one (clip x-clip y)]
    exact Real.rpow_le_rpow_of_exponent_ge' hD hD1 hp.le hp1
  have hP : clip x ^ (k-1) ≤ 1 := pow_le_one₀ hxN hx1
  have h₃ : (clip x-clip y)^p ≤ (x-y)^p := Real.rpow_le_rpow hD hD' hp.le
  calc
    _ ≤ (clip x-clip y) * k * clip x ^ (k-1) := h₁
    _ ≤ (clip x-clip y) * k := mul_le_of_le_one_right
      (mul_nonneg hD (Nat.cast_nonneg _)) hP
    _ ≤ _ := by simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (h₂.trans h₃) (Nat.cast_nonneg k)
end ExcursionNonlinearCap

namespace ExcursionNonlinearCap
theorem cap_young_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (W Y : Ω → ℝ) (hW : Measurable W) (hY : Measurable Y)
    (hn : ∀ᵐ x ∂μ, 0 ≤ Y x ∧ Y x ≤ W x) (k : ℕ)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hD : Integrable (fun x => |W x-Y x|^p) μ) :
    (∫ x, clip (W x)^k ∂μ) - (∫ x, clip (Y x)^k ∂μ) ≤
       (k:ℝ) * ((∫ x, |W x-Y x|^p ∂μ)/p +
         (∫ x, clip (W x)^((k-1:ℕ)*q) ∂μ)/q) := by
  have hBW : ∀ᵐ x ∂μ, 0 ≤ clip (W x) ∧ clip (W x) ≤ 1 :=
    hn.mono (fun x hx => ⟨le_min (hx.1.trans hx.2) zero_le_one, min_le_right _ _⟩)
  have hBY : ∀ᵐ x ∂μ, 0 ≤ clip (Y x) ∧ clip (Y x) ≤ 1 :=
    hn.mono (fun x hx => ⟨le_min hx.1 zero_le_one, min_le_right _ _⟩)
  have hWm : Measurable (fun x => clip (W x)) := hW.min measurable_const
  have hYm : Measurable (fun x => clip (Y x)) := hY.min measurable_const
  have hI (Z : Ω → ℝ) (hZ : Measurable Z) (hB : ∀ᵐ x ∂μ, 0 ≤ Z x ∧ Z x ≤ 1) :
      Integrable (fun x => Z x^k) μ :=
    Integrable.of_bound (hZ.pow_const _).aestronglyMeasurable 1
      (hB.mono (fun x hx => by
        rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx.1 _)]
        exact pow_le_one₀ hx.1 hx.2))
  have hR : Integrable (fun x => clip (W x)^((k-1:ℕ)*q)) μ := by
    apply Integrable.of_bound (hWm.pow_const _).aestronglyMeasurable 1
    filter_upwards [hBW] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1 _)]
    exact Real.rpow_le_one hx.1 hx.2 (mul_nonneg (Nat.cast_nonneg _) hpq.symm.nonneg)
  have hpnt : ∀ᵐ x ∂μ, clip (W x)^k-clip (Y x)^k ≤ (k:ℝ) *
      (|W x-Y x|^p / p + clip (W x)^((k-1:ℕ)*q) / q) := by
    filter_upwards [hn] with x hx
    simpa only [abs_of_nonneg (sub_nonneg.mpr hx.2)] using cap_young hx.1 hx.2 k hpq
  have h := integral_mono_ae ((hI _ hWm hBW).sub (hI _ hYm hBY))
    (((hD.div_const p).add (hR.div_const q)).const_mul (k:ℝ))
    hpnt
  simp only [Pi.sub_apply, Pi.add_apply] at h
  rw [integral_sub (hI _ hWm hBW) (hI _ hYm hBY), integral_const_mul,
    integral_add (hD.div_const p) (hR.div_const q), integral_div, integral_div] at h
  exact h
end ExcursionNonlinearCap

namespace ExcursionNonlinearCap
open Filter
open scoped Topology
theorem transfer_log_limit (F G : ℝ → ℝ) {k L K : ℝ}
    (hF : Tendsto (fun t => F t/(t^k * Real.log t⁻¹)) (𝓝[>] 0) (𝓝 L))
    (hlo : ∀ᶠ t in 𝓝[>] (0:ℝ), G t ≤ F t)
    (hhi : ∀ᶠ t in 𝓝[>] (0:ℝ), F t - G t ≤ K*t^k) :
    Tendsto (fun t => G t/(t^k * Real.log t⁻¹)) (𝓝[>] (0:ℝ)) (𝓝 L) := by
  have hz : Tendsto (fun t : ℝ => (Real.log t⁻¹)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))
  have hz' : Tendsto (fun t : ℝ => K / Real.log t⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hz.const_mul K
  have hlow := hF.sub hz'
  rw [sub_zero] at hlow
  have ht : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ∈ Set.Ioo 0 1 := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0),
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t h₀ h₁
    exact ⟨h₀,h₁⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hF ?_ ?_
  · filter_upwards [ht,hhi] with t htt h
    have ha : 0 < t^k := Real.rpow_pos_of_pos htt.1 _
    have hb : 0 < Real.log t⁻¹ := Real.log_pos ((one_lt_inv₀ htt.1).2 htt.2)
    have hh := (div_le_div_of_nonneg_right h (mul_nonneg ha.le hb.le))
    have he : K*t^k/(t^k * Real.log t⁻¹) = K/Real.log t⁻¹ := by
      field_simp [ha.ne',hb.ne']
    rw [sub_div, he] at hh
    linarith
  · filter_upwards [ht,hlo] with t htt h
    have ha : 0 < t^k := Real.rpow_pos_of_pos htt.1 _
    have hb : 0 < Real.log t⁻¹ := Real.log_pos ((one_lt_inv₀ htt.1).2 htt.2)
    exact div_le_div_of_nonneg_right h (mul_nonneg ha.le hb.le)
end ExcursionNonlinearCap

namespace ExcursionNonlinearCap
open Set
theorem stronger_capped_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : Ω → ℝ) (hW : Measurable W)
    (hn : ∀ᵐ x ∂μ, 0 ≤ W x) {κ r B : ℝ} (hk : 0 < κ) (hr : κ < r)
    (ht : ∀ y > 0, (μ {x | y < W x}).toReal ≤ B / y^κ) :
    (∫ x, clip (W x)^r ∂μ) ≤ B / (1-κ/r) := by
  have hr0 : 0 < r := hk.trans hr
  have hd : -1 < -(κ/r) := by
    have := (div_lt_iff₀ hr0).2 (by simpa using hr : κ < 1*r)
    linarith
  let X := fun x => W x ^ r
  let g := fun t : ℝ => (μ {x | t < X x}).toReal
  have hXm : Measurable X := hW.pow_const _
  have hXn : ∀ᵐ x ∂μ, 0 ≤ X x := hn.mono fun x hx => Real.rpow_nonneg hx _
  have hclip : (fun x => clip (W x)^r) =ᵐ[μ] (fun x => min (X x) 1) := by
    filter_upwards [hn] with x hx
    unfold clip X
    rcases le_total (W x) 1 with h|h
    · rw [min_eq_left h,min_eq_left (Real.rpow_le_one hx h hr0.le)]
    · rw [min_eq_right h, Real.one_rpow,
        min_eq_right (Real.one_le_rpow h hr0.le)]
  rw [integral_congr_ae hclip, ExcursionCappedMoment.cap_layercake μ X hXm hXn zero_le_one]
  have hm : Antitone g := fun _ _ hx => ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono (fun _ hy => lt_of_le_of_lt hx hy))
  have hPow : IntervalIntegrable (fun u : ℝ => u^(-(κ/r))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hd
  have hbound : ∀ t ∈ Ioo (0:ℝ) 1, g t ≤ B*t^(-(κ/r)) := by
    intro t ht0
    have hh : 0 < t := ht0.1
    have hset : μ {x | t < X x} = μ {x | t^(r⁻¹) < W x} := by
      apply measure_congr
      filter_upwards [hn] with x hx
      change (t < W x ^ r) ↔ (t^(r⁻¹) < W x)
      rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hh.le _) hx hr0,
        Real.rpow_inv_rpow hh.le hr0.ne']
    change (μ {x | t < X x}).toReal ≤ _
    rw [hset]
    have h := ht (t^(r⁻¹)) (Real.rpow_pos_of_pos hh _)
    rw [← Real.rpow_mul hh.le, div_eq_mul_inv, ← Real.rpow_neg hh.le] at h
    convert h using 3; ring
  calc
    _ ≤ ∫ u in (0:ℝ)..1, B*u^(-(κ/r)) :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hm.intervalIntegrable
        (hPow.const_mul B) hbound
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hd)]
      have hne : -(κ/r)+1 ≠ 0 := by linarith
      rw [Real.one_rpow, Real.zero_rpow hne, sub_zero]
      ring
end ExcursionNonlinearCap

namespace ExcursionNonlinearCap
open Filter
open scoped Topology

theorem coupled_integer_cap_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (Y : ℝ → Ω → ℝ)
    (hXm : Measurable X) (hXn : ∀ᵐ x ∂μ, 0 ≤ X x)
    (hYm : ∀ t, Measurable (Y t))
    (hYn : ∀ t > 0, ∀ᵐ x ∂μ, 0 ≤ Y t x ∧ Y t x ≤ t*X x)
    {k : ℕ} (hk : 0 < k) {p q B K C : ℝ}
    (hpq : p.HolderConjugate q) (hr : (k:ℝ) < (k-1:ℕ)*q)
    (htail : ∀ y > 0, (μ {x | y < X x}).toReal ≤ B / y^(k:ℝ))
    (hlim : Tendsto (fun y => y^(k:ℝ) * (μ {x | y < X x}).toReal) atTop (𝓝 C))
    (hD : ∀ t > 0, Integrable (fun x => |t*X x - Y t x|^p) μ)
    (hK : ∀ t > 0, (∫ x, |t*X x - Y t x|^p ∂μ) ≤ K*t^(k:ℝ)) :
    Tendsto (fun t => (∫ x, clip (Y t x)^k ∂μ)/(t^(k:ℝ)*Real.log t⁻¹))
      (𝓝[>] 0) (𝓝 ((k:ℝ)*C)) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let r : ℝ := (k-1:ℕ)*q
  let D := 1-(k:ℝ)/r
  have hr0 : 0 < r := hk'.trans hr
  have hd : 0 < D := sub_pos.mpr ((div_lt_iff₀ hr0).2 (by simpa using hr))
  let F := fun t : ℝ => ∫ x, clip (t*X x)^k ∂μ
  let G := fun t : ℝ => ∫ x, clip (Y t x)^k ∂μ
  have hF : Tendsto (fun t => F t/(t^(k:ℝ)*Real.log t⁻¹)) (𝓝[>] 0) (𝓝 ((k:ℝ)*C)) := by
    have ht := ExcursionCappedMoment.cap_power_small_t μ X hXm hXn hk' hlim
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t ht
    have ht0 : 0 < t := ht
    have hh : (fun x => min ((t*X x)^(k:ℝ)) 1) =ᵐ[μ] (fun x => clip (t*X x)^k) := by
      filter_upwards [hXn] with x hx
      let w := t*X x
      have hw : 0 ≤ w := mul_nonneg ht0.le hx
      change min (w^(k:ℝ)) 1 = (min w 1)^k
      rcases le_total w 1 with h|h
      · rw [min_eq_left h, min_eq_left (Real.rpow_le_one hw h hk'.le), Real.rpow_natCast]
      · rw [min_eq_right h, min_eq_right (Real.one_le_rpow h hk'.le), one_pow]
    exact congrArg (· / (t^(k:ℝ)*Real.log t⁻¹)) (integral_congr_ae hh)
  have hM (Z : Ω → ℝ) (hZm : Measurable Z)
      (hZ : ∀ᵐ x ∂μ, 0 ≤ Z x) : Integrable (fun x => clip (Z x)^k) μ := by
    apply Integrable.of_bound ((hZm.min measurable_const).pow_const _).aestronglyMeasurable 1
    filter_upwards [hZ] with x hx
    have hn : 0 ≤ clip (Z x) := le_min hx zero_le_one
    change ‖clip (Z x)^k‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hn _)]
    exact pow_le_one₀ hn (min_le_right _ _)
  apply transfer_log_limit F G (K := (k:ℝ) * (K/p+B/D/q)) hF
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t ht
    have ht0 : 0 < t := ht
    apply integral_mono_ae (hM (Y t) (hYm t) ((hYn t ht0).mono fun _ h => h.1))
      (hM (fun x => t*X x) (measurable_const.mul hXm)
        (hXn.mono fun _ h => mul_nonneg ht0.le h))
    filter_upwards [hYn t ht0] with x hx
    exact pow_le_pow_left₀ (le_min hx.1 zero_le_one) (min_le_min_right _ hx.2) _
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t ht
    have ht0 : 0 < t := ht
    have hb (y : ℝ) (hy : 0 < y) : (μ {x | y < t*X x}).toReal ≤
        (B*t^(k:ℝ)) / y^(k:ℝ) := by
      have hset : {x | y < t*X x} = {x | y/t < X x} := by
        ext x
        change y < t*X x ↔ y/t < X x
        rw [div_lt_iff₀ ht0, mul_comm]
      rw [hset]
      have h := htail (y/t) (div_pos hy ht0)
      rw [Real.div_rpow hy.le ht0.le] at h
      convert h using 1
      field_simp [(Real.rpow_pos_of_pos ht0 _).ne', (Real.rpow_pos_of_pos hy _).ne']
    have hB := stronger_capped_moment μ (fun x => t*X x) (measurable_const.mul hXm)
      (hXn.mono fun _ h => mul_nonneg ht0.le h) hk' hr hb
    have hh := cap_young_integral μ (fun x => t*X x) (Y t)
      (measurable_const.mul hXm) (hYm t) (hYn t ht0) k hpq (hD t ht0)
    change F t-G t ≤ _
    refine hh.trans ?_
    have h₁ := div_le_div_of_nonneg_right (hK t ht0) hpq.nonneg
    have h₂ := div_le_div_of_nonneg_right hB hpq.symm.nonneg
    have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hk'.le
    exact h.trans_eq (by dsimp [D,r]; ring)
end ExcursionNonlinearCap

namespace ExcursionNonlinearCap
open Filter
open scoped Topology
theorem coupled_integer_cap_limit_small_p {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (Y : ℝ → Ω → ℝ)
    (hXm : Measurable X) (hXn : ∀ᵐ x ∂μ, 0 ≤ X x)
    (hYm : ∀ t, Measurable (Y t))
    (hYn : ∀ t > 0, ∀ᵐ x ∂μ, 0 ≤ Y t x ∧ Y t x ≤ t*X x)
    {k : ℕ} (hk : 0 < k) {p K C : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1)
    (hlim : Tendsto (fun y => y^(k:ℝ) * (μ {x | y < X x}).toReal) atTop (𝓝 C))
    (hD : ∀ t > 0, Integrable (fun x => |t*X x - Y t x|^p) μ)
    (hK : ∀ t > 0, (∫ x, |t*X x - Y t x|^p ∂μ) ≤ K*t^(k:ℝ)) :
    Tendsto (fun t => (∫ x, clip (Y t x)^k ∂μ)/(t^(k:ℝ)*Real.log t⁻¹))
      (𝓝[>] 0) (𝓝 ((k:ℝ)*C)) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let F := fun t : ℝ => ∫ x, clip (t*X x)^k ∂μ
  let G := fun t : ℝ => ∫ x, clip (Y t x)^k ∂μ
  have hF : Tendsto (fun t => F t/(t^(k:ℝ)*Real.log t⁻¹)) (𝓝[>] 0) (𝓝 ((k:ℝ)*C)) := by
    have ht := ExcursionCappedMoment.cap_power_small_t μ X hXm hXn hk' hlim
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t ht
    have ht0 : 0 < t := ht
    have hh : (fun x => min ((t*X x)^(k:ℝ)) 1) =ᵐ[μ] (fun x => clip (t*X x)^k) := by
      filter_upwards [hXn] with x hx
      let w := t*X x
      have hw : 0 ≤ w := mul_nonneg ht0.le hx
      change min (w^(k:ℝ)) 1 = (min w 1)^k
      rcases le_total w 1 with h|h
      · rw [min_eq_left h, min_eq_left (Real.rpow_le_one hw h hk'.le), Real.rpow_natCast]
      · rw [min_eq_right h, min_eq_right (Real.one_le_rpow h hk'.le), one_pow]
    exact congrArg (· / (t^(k:ℝ)*Real.log t⁻¹)) (integral_congr_ae hh)
  have hM (Z : Ω → ℝ) (hZm : Measurable Z)
      (hZ : ∀ᵐ x ∂μ, 0 ≤ Z x) : Integrable (fun x => clip (Z x)^k) μ := by
    apply Integrable.of_bound ((hZm.min measurable_const).pow_const _).aestronglyMeasurable 1
    filter_upwards [hZ] with x hx
    have hn : 0 ≤ clip (Z x) := le_min hx zero_le_one
    change ‖clip (Z x)^k‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hn _)]
    exact pow_le_one₀ hn (min_le_right _ _)
  apply transfer_log_limit F G (K := (k:ℝ)*K) hF
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t ht
    have ht0 : 0 < t := ht
    apply integral_mono_ae (hM (Y t) (hYm t) ((hYn t ht0).mono fun _ h => h.1))
      (hM (fun x => t*X x) (measurable_const.mul hXm)
        (hXn.mono fun _ h => mul_nonneg ht0.le h))
    filter_upwards [hYn t ht0] with x hx
    exact pow_le_pow_left₀ (le_min hx.1 zero_le_one) (min_le_min_right _ hx.2) _
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t ht
    have ht0 : 0 < t := ht
    have hW := hM (fun x => t*X x) (measurable_const.mul hXm)
      (hXn.mono fun _ h => mul_nonneg ht0.le h)
    have hY := hM (Y t) (hYm t) ((hYn t ht0).mono fun _ h => h.1)
    have hh : ∀ᵐ x ∂μ, clip (t*X x)^k - clip (Y t x)^k ≤ (k:ℝ)*|t*X x-Y t x|^p := by
      filter_upwards [hYn t ht0] with x hx
      rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
      exact cap_small_p hx.1 hx.2 k hp hp1
    have h := integral_mono_ae (hW.sub hY) ((hD t ht0).const_mul (k:ℝ)) hh
    simp only [Pi.sub_apply] at h
    rw [integral_sub hW hY, integral_const_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hK t ht0) hk'.le).trans_eq (by ring))

end ExcursionNonlinearCap
