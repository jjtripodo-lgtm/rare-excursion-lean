module

public import RareRawRN
public import RareExcursionLogCoupling
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace RarePhysicalMultiplier
variable {Y : Type*} [MeasurableSpace Y]

theorem emission_ratio_mean (μ ν : Measure Y) [IsProbabilityMeasure ν]
    (h : ν ≪ μ) [IsProbabilityMeasure μ] :
    (∫⁻ y, ENNReal.ofReal ((ν.rnDeriv μ y).toReal) ∂μ) = 1 := by
  calc
    _ = ∫⁻ y, ν.rnDeriv μ y ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [Measure.rnDeriv_ne_top ν μ] with y hy
      exact ENNReal.ofReal_toReal hy
    _ = _ := by rw [Measure.lintegral_rnDeriv h, measure_univ]

noncomputable def multiplier (a q : ℝ) (μ ν : Measure Y) (y : Y) : ℝ :=
  (q/(1-a)) * (ν.rnDeriv μ y).toReal

theorem multiplier_nonnegative (a q : ℝ) (μ ν : Measure Y)
    (ha1 : a < 1) (hq : 0 ≤ q) (y : Y) : 0 ≤ multiplier a q μ ν y :=
  mul_nonneg (div_nonneg hq (sub_nonneg.mpr ha1.le)) ENNReal.toReal_nonneg

theorem multiplier_measurable (a q : ℝ) (μ ν : Measure Y) :
    Measurable (multiplier a q μ ν) :=
  measurable_const.mul (Measure.measurable_rnDeriv ν μ).ennreal_toReal

theorem multiplier_mean (a q : ℝ) (μ ν : Measure Y)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (h : ν ≪ μ)
    (ha1 : a < 1) (hq : 0 ≤ q) :
    (∫⁻ y, ENNReal.ofReal (multiplier a q μ ν y) ∂μ) = ENNReal.ofReal (q/(1-a)) := by
  have hr : Measurable (fun y => ENNReal.ofReal (ν.rnDeriv μ y).toReal) :=
    (Measure.measurable_rnDeriv ν μ).ennreal_toReal.ennreal_ofReal
  simp_rw [multiplier, ENNReal.ofReal_mul (div_nonneg hq (sub_nonneg.mpr ha1.le))]
  rw [lintegral_const_mul _ hr, emission_ratio_mean μ ν h, mul_one]

theorem multiplier_mean_real (a q : ℝ) (μ ν : Measure Y)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (h : ν ≪ μ)
    (ha1 : a < 1) (hq : 0 ≤ q) :
    Integrable (multiplier a q μ ν) μ ∧ (∫ y, multiplier a q μ ν y ∂μ) = q/(1-a) := by
  have hnn : 0 ≤ᵐ[μ] multiplier a q μ ν := .of_forall (multiplier_nonnegative a q μ ν ha1 hq)
  have hi : Integrable (multiplier a q μ ν) μ :=
    ⟨(multiplier_measurable a q μ ν).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).2 (by rw [multiplier_mean a q μ ν h ha1 hq]; exact ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  have he := ofReal_integral_eq_lintegral_ofReal hi hnn
  rw [multiplier_mean a q μ ν h ha1 hq] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn)
    (div_nonneg hq (sub_nonneg.mpr ha1.le))).1 he

open RareRawRN
open RareExcursionLogCoupling
open ExcursionCoupling
noncomputable def pairCost (A : Y → ℝ) (t x y : ℝ) :
    (n : Nat) → Word Y n → ℝ≥0∞
  | 0, _ => 0
  | n+1, (z,zs) => ENNReal.ofReal |Real.log (1+x)-Real.log (1+y)| +
    pairCost A t (F (A z) t x) (F (A z) t y) n zs

theorem pairCost_measurable {A : Y → ℝ} (hm : Measurable A) (t : ℝ) (n : Nat) :
    Measurable (fun w : (ℝ × ℝ) × Word Y n => pairCost A t w.1.1 w.1.2 n w.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hx : Measurable (fun w : (ℝ × ℝ) × (Y × Word Y n) => w.1.1) := measurable_fst.comp measurable_fst
    have hy : Measurable (fun w : (ℝ × ℝ) × (Y × Word Y n) => w.1.2) := measurable_snd.comp measurable_fst
    have hz : Measurable (fun w : (ℝ × ℝ) × (Y × Word Y n) => A w.2.1) :=
      hm.comp (measurable_fst.comp measurable_snd)
    have fM {u : ((ℝ × ℝ) × (Y × Word Y n)) → ℝ} (hu : Measurable u) :
        Measurable (fun w => F (A w.2.1) t (u w)) :=
      (hz.mul (measurable_const.add hu)).div (measurable_const.add hu)
    have hg₀ : Measurable (fun w => Real.log (1+w.1.1)-Real.log (1+w.1.2) :
        ((ℝ × ℝ) × (Y × Word Y n)) → ℝ) :=
      (measurable_const.add hx).log.sub (measurable_const.add hy).log
    exact (continuous_abs.measurable.comp hg₀).ennreal_ofReal.add
      (ih.comp (((fM hx).prodMk (fM hy)).prodMk (measurable_snd.comp measurable_snd)))

theorem pairCost_budget (μ : Measure Y) [IsProbabilityMeasure μ] (A : Y → ℝ)
    (hm : Measurable A) (hA : ∀ z, 0 ≤ A z) (r : ℝ≥0∞)
    (hr : (∫⁻ z, ENNReal.ofReal (A z) ∂μ) = r)
    {t x y : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : Nat) :
    (∫⁻ z, pairCost A t x y n z ∂nullWord μ n) ≤
      ENNReal.ofReal |x-y| * ∑ j ∈ Finset.range n, r^j := by
  induction n generalizing x y with
  | zero => simp [pairCost]
  | succ n ih =>
    let c := ENNReal.ofReal |Real.log (1+x)-Real.log (1+y)|
    let d := ∑ j ∈ Finset.range n, r^j
    have hQ := null_probability μ n
    have hmk : Measurable (fun w : Word Y (n+1) => ((x,y),w)) :=
      Measurable.prodMk (measurable_const : Measurable (fun _ : Word Y (n+1) => (x,y))) measurable_id
    have hmP : Measurable (fun w : (ℝ × ℝ) × Word Y (n+1) =>
        pairCost A t w.1.1 w.1.2 (n+1) w.2) := pairCost_measurable (A := A) hm t (n+1)
    have hmF : Measurable (fun w : Word Y (n+1) => pairCost A t x y (n+1) w) := by
      change Measurable ((fun w : (ℝ × ℝ) × Word Y (n+1) =>
        pairCost A t w.1.1 w.1.2 (n+1) w.2) ∘ (fun w : Word Y (n+1) => ((x,y),w)))
      exact hmP.comp hmk
    change (∫⁻ z, pairCost A t x y (n+1) z ∂μ.prod (nullWord μ n)) ≤ _
    rw [lintegral_prod _ hmF.aemeasurable]
    have he : (fun z => ∫⁻ zs, pairCost A t x y (n+1) (z,zs) ∂nullWord μ n) =
      fun z => c + ∫⁻ zs, pairCost A t (F (A z) t x) (F (A z) t y) n zs ∂nullWord μ n := by
      funext z
      change (∫⁻ zs, c + pairCost A t (F (A z) t x) (F (A z) t y) n zs ∂nullWord μ n) = _
      rw [lintegral_add_left measurable_const, lintegral_const, hQ.measure_univ, mul_one]
    rw [he, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      Finset.sum_range_succ', pow_zero,
      add_comm (∑ j ∈ Finset.range n, r^(j+1)) 1]
    change c + (∫⁻ z, ∫⁻ zs, pairCost A t (F (A z) t x) (F (A z) t y) n zs ∂nullWord μ n ∂μ)
      ≤ ENNReal.ofReal |x-y| * (1 + ∑ j ∈ Finset.range n, r^(j+1))
    have hrange : (∑ j ∈ Finset.range n, r^(j+1)) = r*d := by
      simp only [d, pow_succ', Finset.mul_sum]
    rw [hrange, mul_add, mul_one]
    refine add_le_add (ENNReal.ofReal_le_ofReal (log1p_control hx hy)) ?_
    calc
      _ ≤ ∫⁻ z, (ENNReal.ofReal |x-y| * d) * ENNReal.ofReal (A z) ∂μ := by
        apply lintegral_mono
        intro z
        have hx' : 0 ≤ F (A z) t x := div_nonneg (mul_nonneg (hA z) (add_nonneg ht hx))
          (add_nonneg zero_le_one hx)
        have hy' : 0 ≤ F (A z) t y := div_nonneg (mul_nonneg (hA z) (add_nonneg ht hy))
          (add_nonneg zero_le_one hy)
        calc
          _ ≤ ENNReal.ofReal |F (A z) t x - F (A z) t y| * d := ih hx' hy'
          _ ≤ ENNReal.ofReal (A z * |x-y|) * d :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal (step_lipschitz (hA z) ht ht1 hx hy)) _
          _ = _ := by simp [ENNReal.ofReal_mul (hA z), mul_comm, mul_left_comm]
      _ = _ := by rw [lintegral_const_mul _ hm.ennreal_ofReal, hr, mul_assoc, mul_comm d r]

end RarePhysicalMultiplier
