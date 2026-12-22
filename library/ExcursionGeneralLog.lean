module

public import RareRawRN
public import RareRawHMM
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace RareRawRN
variable {Y : Type*} [MeasurableSpace Y]


theorem log_rn_integrable (a q : ℝ) (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ν ≪ μ)
    (ha : 0 ≤ a) (ha1 : a < 1) (hq : 0 ≤ q) (hq1 : q < 1) (n : Nat) :
    let P := observedWord (transition a q) μ ν (stationary a q) n
    let Q := nullWord μ n
    Integrable (fun x => Real.log ((P.rnDeriv Q x).toReal)) Q := by
  dsimp only
  let P := observedWord (transition a q) μ ν (stationary a q) n
  let Q := nullWord μ n
  change Integrable (fun x => Real.log ((P.rnDeriv Q x).toReal)) Q
  have : IsProbabilityMeasure P := geometric_hmm_probability a q μ ν ha ha1.le hq hq1 n
  let d := stationary a q false * (transition a q false false)^n
  have hq' : 0 < 1-q := sub_pos.mpr hq1
  have hw : 0 < stationary a q false := ENNReal.ofReal_pos.mpr
    (div_pos hq' (add_pos_of_pos_of_nonneg hq' ha))
  have ht : 0 < transition a q false false := ENNReal.ofReal_pos.mpr (sub_pos.mpr ha1)
  have hd : 0 < d := pos_iff_ne_zero.mpr (mul_ne_zero hw.ne' (pow_ne_zero _ ht.ne'))
  have hb : ∀ᵐ x ∂Q, d ≤ P.rnDeriv Q x := by
    filter_upwards [geometric_hmm_rn a q μ ν h n] with x hx
    rw [hx]
    exact observed_background_bound _ _ _ _ x
  have hne : d ≠ ∞ := by
    dsimp [d, stationary, transition]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hdR : 0 < d.toReal := ENNReal.toReal_pos hd.ne' hne
  have hD : Integrable (fun x => (P.rnDeriv Q x).toReal) Q :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top _ _).ne
  have hInt : Integrable (fun x => (P.rnDeriv Q x).toReal + ‖Real.log d.toReal‖) Q :=
    hD.add (integrable_const _)
  apply hInt.mono'
  · exact ((Measure.measurable_rnDeriv _ _).ennreal_toReal.log).aestronglyMeasurable
  · filter_upwards [hb, Measure.rnDeriv_ne_top P Q] with x hx hx'
    have hle : d.toReal ≤ (P.rnDeriv Q x).toReal := ENNReal.toReal_mono hx' hx
    · exact (abs_le.mpr ⟨by
        have hm := Real.strictMonoOn_log.monotoneOn (show d.toReal ∈ Set.Ioi 0 from hdR)
          (show (P.rnDeriv Q x).toReal ∈ Set.Ioi 0 from hdR.trans_le hle) hle
        have hn := neg_abs_le (Real.log d.toReal)
        have hz : 0 ≤ (P.rnDeriv Q x).toReal := ENNReal.toReal_nonneg
        rw [Real.norm_eq_abs]
        linarith,
      by
        rw [Real.norm_eq_abs]
        exact (Real.log_le_self ENNReal.toReal_nonneg).trans (le_add_of_nonneg_right (abs_nonneg _))⟩)

def ratios (r : Y → ℝ) : (n : Nat) → Word Y n → List ℝ
  | 0, _ => []
  | n+1, (z,zs) => r z :: ratios r n zs

omit [MeasurableSpace Y] in
theorem ratios_length (r : Y → ℝ) (n : Nat) (x : Word Y n) : (ratios r n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨x,xs⟩
    simp [ratios, ih xs]

omit [MeasurableSpace Y] in
theorem ratios_nonneg (r : Y → ℝ) (hr : ∀ y, 0 ≤ r y) (n : Nat) (x : Word Y n) :
    ∀ z ∈ ratios r n x, 0 ≤ z := by
  induction n with
  | zero => simp [ratios]
  | succ n ih =>
    rcases x with ⟨x,xs⟩
    intro z hz
    rw [ratios, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hr x
    · exact ih xs z hz

theorem hidden_nonneg (a q : ℝ) (xs : List ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hx : ∀ z ∈ xs, 0 ≤ z) (s : Bool) :
    0 ≤ RareRawHMM.hidden a q xs s := by
  induction xs generalizing s with
  | nil => exact zero_le_one
  | cons x xs ih =>
    have h := hx x (by simp)
    have htail : ∀ z ∈ xs, 0 ≤ z := fun z hz => hx z (by simp [hz])
    have h0 := ih htail false
    have h1 := ih htail true
    cases s
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha1) h0)
        (mul_nonneg (mul_nonneg ha h) h1)
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq1) h0)
        (mul_nonneg (mul_nonneg hq h) h1)

omit [MeasurableSpace Y] in
theorem density_real (a q : ℝ) (r : Y → ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : ∀ z, 0 ≤ r z)
    (n : Nat) (x : Word Y n) (s : Bool) :
    density (transition a q) (fun y => ENNReal.ofReal (r y)) n s x =
      ENNReal.ofReal (RareRawHMM.hidden a q (ratios r n x) s) := by
  induction n generalizing s with
  | zero => simp [density, ratios, RareRawHMM.hidden]
  | succ n ih =>
    rcases x with ⟨y,ys⟩
    have hxs := ratios_nonneg r hr n ys
    have h0 := hidden_nonneg a q (ratios r n ys) ha ha1 hq hq1 hxs false
    have h1 := hidden_nonneg a q (ratios r n ys) ha ha1 hq hq1 hxs true
    cases s <;>
      simp only [density, ratios, RareRawHMM.hidden, transition, ih ys false, ih ys true]
    · rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ha1) h0)
        (mul_nonneg (mul_nonneg ha (hr y)) h1),
        ENNReal.ofReal_mul (sub_nonneg.mpr ha1),
        ENNReal.ofReal_mul (mul_nonneg ha (hr y)), ENNReal.ofReal_mul ha, mul_assoc]
    · rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hq1) h0)
        (mul_nonneg (mul_nonneg hq (hr y)) h1),
        ENNReal.ofReal_mul (sub_nonneg.mpr hq1),
        ENNReal.ofReal_mul (mul_nonneg hq (hr y)), ENNReal.ofReal_mul hq, mul_assoc]

theorem raw_general_log (a q : ℝ) (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ν ≪ μ) (n : Nat)
    (ha : 0 ≤ a) (ha1 : a < 1) (hq : 0 ≤ q) (hq1 : q < 1) :
    let Q := nullWord μ n
    let P := observedWord (transition a q) μ ν (stationary a q) n
    let w := RareRawHMM.stationary a q
    ∀ᵐ x ∂Q,
      let xs := ratios (fun y => (ν.rnDeriv μ y).toReal) n x
      let last := RareRawHMM.forward a q w xs
      Real.log ((P.rnDeriv Q x).toReal) =
        Real.log ((1-q)/(1-q+a)) + (n : ℝ)*Real.log (1-a) +
          RareRawHMM.logIncrements a q w xs +
          Real.log (1+(1-a)*RareRawHMM.odds a q last/(1-q)) := by
  let r : Y → ℝ := fun y => (ν.rnDeriv μ y).toReal
  let R : Y → ℝ≥0∞ := fun y => ENNReal.ofReal (r y)
  let w := RareRawHMM.stationary a q
  have hr : ∀ y, 0 ≤ r y := fun _ => ENNReal.toReal_nonneg
  have hR : Measurable R := ENNReal.measurable_ofReal.comp
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hν : μ.withDensity R = ν := by
    refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq ν μ h)
    filter_upwards [Measure.rnDeriv_ne_top ν μ] with y hy
    exact ENNReal.ofReal_toReal hy
  have H : observedWord (transition a q) μ ν (stationary a q) n =
      (nullWord μ n).withDensity (observedDensity (transition a q) R (stationary a q) n) := by
    have hf := density_measurable (transition a q) hR n false
    have hg := density_measurable (transition a q) hR n true
    have hs : Measurable (stationary a q false • density (transition a q) R n false) :=
      measurable_const.mul hf
    unfold observedWord observedDensity
    rw [raw_density (transition a q) μ ν hR hν n false,
      raw_density (transition a q) μ ν hR hν n true, withDensity_add_left hs,
      withDensity_smul _ hf, withDensity_smul _ hg]
  have Heq : (observedWord (transition a q) μ ν (stationary a q) n).rnDeriv (nullWord μ n)
      =ᵐ[nullWord μ n] observedDensity (transition a q) R (stationary a q) n := by
    rw [H]
    exact Measure.rnDeriv_withDensity _ (observedDensity_measurable _ hR _ _)
  filter_upwards [Heq] with x hx
  dsimp only
  rw [hx]
  let xs := ratios r n x
  have hx₀ := ratios_nonneg r hr n x
  have hF := hidden_nonneg a q xs ha ha1.le hq hq1.le hx₀ false
  have hT := hidden_nonneg a q xs ha ha1.le hq hq1.le hx₀ true
  have hden := add_pos_of_pos_of_nonneg (sub_pos.mpr hq1) ha
  have hw₀ : 0 ≤ w.1 := div_nonneg (sub_nonneg.mpr hq1.le) hden.le
  have hw₁ : 0 ≤ w.2 := div_nonneg ha hden.le
  have hd : (observedDensity (transition a q) R (stationary a q) n x).toReal =
      w.1 * RareRawHMM.hidden a q xs false + w.2 * RareRawHMM.hidden a q xs true := by
    change (ENNReal.ofReal w.1 * density _ _ n false x +
      ENNReal.ofReal w.2 * density _ _ n true x).toReal = _
    rw [density_real a q r ha ha1.le hq hq1.le hr n x false,
      density_real a q r ha ha1.le hq hq1.le hr n x true,
      ← ENNReal.ofReal_mul hw₀, ← ENNReal.ofReal_mul hw₁,
      ← ENNReal.ofReal_add (mul_nonneg hw₀ hF) (mul_nonneg hw₁ hT),
      ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hw₀ hF) (mul_nonneg hw₁ hT))]
  rw [hd]
  have hlen : xs.length = n := ratios_length r n x
  simpa only [hlen] using RareRawHMM.rawLogLikelihood a q xs ha ha1 hq hq1 hx₀


theorem integrated_raw_general_log (a q : ℝ) (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ν ≪ μ) (n : Nat)
    (ha : 0 ≤ a) (ha1 : a < 1) (hq : 0 ≤ q) (hq1 : q < 1) :
    let Q := nullWord μ n
    let P := observedWord (transition a q) μ ν (stationary a q) n
    let w := RareRawHMM.stationary a q
    (∫ x, -Real.log ((P.rnDeriv Q x).toReal) ∂Q) =
    ∫ x, -(Real.log ((1-q)/(1-q+a)) + (n : ℝ)*Real.log (1-a) +
      RareRawHMM.logIncrements a q w (ratios (fun y => (ν.rnDeriv μ y).toReal) n x) +
      Real.log (1+(1-a)*RareRawHMM.odds a q
        (RareRawHMM.forward a q w (ratios (fun y => (ν.rnDeriv μ y).toReal) n x))/(1-q))) ∂Q := by
  apply integral_congr_ae
  filter_upwards [raw_general_log a q μ ν h n ha ha1 hq hq1] with x hx
  exact congrArg Neg.neg hx
end RareRawRN
