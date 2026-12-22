module

public import RareExcursionStatements
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace RareRawRN
universe u
variable {Y : Type u} [MeasurableSpace Y]
instance nullFinite (μ : Measure Y) [IsFiniteMeasure μ] (n : Nat) :
    IsFiniteMeasure (nullWord μ n) := by
  induction n with
  | zero => exact inferInstanceAs (IsFiniteMeasure (Measure.dirac (PUnit.unit : PUnit.{u+1})))
  | succ n ih =>
    exact inferInstanceAs (IsFiniteMeasure (μ.prod (nullWord μ n)))

noncomputable def density (p : Bool → Bool → ℝ≥0∞) (r : Y → ℝ≥0∞) :
    (n : Nat) → Bool → Word Y n → ℝ≥0∞
  | 0, _, _ => 1
  | n+1, s, (y,z) => p s false * density p r n false z +
                       p s true * (r y * density p r n true z)

theorem density_measurable (p : Bool → Bool → ℝ≥0∞) {r : Y → ℝ≥0∞}
    (hr : Measurable r) (n : Nat) (s : Bool) : Measurable (density p r n s) := by
  induction n generalizing s with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_const.mul ((ih false).comp measurable_snd)).add
      (measurable_const.mul ((hr.comp measurable_fst).mul ((ih true).comp measurable_snd)))

theorem raw_density (p : Bool → Bool → ℝ≥0∞) (μ ν : Measure Y)
    [IsFiniteMeasure μ] {r : Y → ℝ≥0∞} (hr : Measurable r)
    (hν : μ.withDensity r = ν) (n : Nat) (s : Bool) :
    rawWord p μ ν n s = (nullWord μ n).withDensity (density p r n s) := by
  induction n generalizing s with
  | zero => change Measure.dirac PUnit.unit = (Measure.dirac PUnit.unit).withDensity (fun _ => 1)
            simp
  | succ n ih =>
    change p s false • μ.prod (rawWord p μ ν n false) +
      p s true • ν.prod (rawWord p μ ν n true) =
      (μ.prod (nullWord μ n)).withDensity
        (fun z => p s false * density p r n false z.2 + p s true * (r z.1 * density p r n true z.2))
    rw [ih false, ih true, ← hν,
      prod_withDensity_right (density_measurable p hr n false),
      prod_withDensity hr (density_measurable p hr n true)]
    rw [show (fun z : Y × Word Y n =>
        p s false * density p r n false z.2 + p s true * (r z.1 * density p r n true z.2)) =
        p s false • (fun z : Y × Word Y n => density p r n false z.2) +
        p s true • (fun z : Y × Word Y n => r z.1 * density p r n true z.2) by rfl]
    let f : Y × Word Y n → ℝ≥0∞ := fun z => density p r n false z.2
    let g : Y × Word Y n → ℝ≥0∞ := fun z => r z.1 * density p r n true z.2
    have hf : Measurable f := (density_measurable p hr n false).comp measurable_snd
    have hg : Measurable g := (hr.comp measurable_fst).mul ((density_measurable p hr n true).comp measurable_snd)
    have hsf : Measurable (p s false • f) := measurable_const.mul hf
    change p s false • (μ.prod (nullWord μ n)).withDensity f +
      p s true • (μ.prod (nullWord μ n)).withDensity g =
      (μ.prod (nullWord μ n)).withDensity (p s false • f + p s true • g)
    rw [withDensity_add_left hsf, withDensity_smul _ hf, withDensity_smul _ hg]

theorem raw_rn (p : Bool → Bool → ℝ≥0∞) (μ ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ν ≪ μ) (n : Nat) (s : Bool) :
    rawWord p μ ν n s =
      (nullWord μ n).withDensity (density p (ν.rnDeriv μ) n s) :=
  raw_density p μ ν (Measure.measurable_rnDeriv _ _) (Measure.withDensity_rnDeriv_eq _ _ h) n s


noncomputable def observedDensity (p : Bool → Bool → ℝ≥0∞) (r : Y → ℝ≥0∞)
    (w : Bool → ℝ≥0∞) (n : Nat) : Word Y n → ℝ≥0∞ :=
  w false • density p r n false + w true • density p r n true

theorem observedDensity_measurable (p : Bool → Bool → ℝ≥0∞) {r : Y → ℝ≥0∞}
    (hr : Measurable r) (w : Bool → ℝ≥0∞) (n : Nat) : Measurable (observedDensity p r w n) :=
  (measurable_const.mul (density_measurable p hr n false)).add
    (measurable_const.mul (density_measurable p hr n true))

theorem observed_rn (p : Bool → Bool → ℝ≥0∞) (μ ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ν ≪ μ)
    (w : Bool → ℝ≥0∞) (n : Nat) :
    observedWord p μ ν w n =
      (nullWord μ n).withDensity (observedDensity p (ν.rnDeriv μ) w n) := by
  have hf := density_measurable p (Measure.measurable_rnDeriv ν μ) n false
  have hg := density_measurable p (Measure.measurable_rnDeriv ν μ) n true
  have hs : Measurable (w false • density p (ν.rnDeriv μ) n false) :=
    measurable_const.mul hf
  unfold observedWord observedDensity
  rw [raw_rn p μ ν h n false, raw_rn p μ ν h n true, withDensity_add_left hs,
    withDensity_smul _ hf, withDensity_smul _ hg]

theorem observed_rn_ae (p : Bool → Bool → ℝ≥0∞) (μ ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ν ≪ μ)
    (w : Bool → ℝ≥0∞) (n : Nat) :
    (observedWord p μ ν w n).rnDeriv (nullWord μ n) =ᵐ[nullWord μ n]
      observedDensity p (ν.rnDeriv μ) w n := by
  rw [observed_rn p μ ν h w n]
  exact Measure.rnDeriv_withDensity _ (observedDensity_measurable p (Measure.measurable_rnDeriv ν μ) w n)

theorem geometric_hmm_rn (a q : ℝ) (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ν ≪ μ) (n : Nat) :
    (observedWord (transition a q) μ ν (stationary a q) n).rnDeriv (nullWord μ n)
      =ᵐ[nullWord μ n] observedDensity (transition a q) (ν.rnDeriv μ) (stationary a q) n :=
  observed_rn_ae _ μ ν h _ n

theorem raw_probability (p : Bool → Bool → ℝ≥0∞) (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : ∀ s, p s false + p s true = 1) (n : Nat) (s : Bool) :
    IsProbabilityMeasure (rawWord p μ ν n s) := by
  induction n generalizing s with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac (PUnit.unit : PUnit.{u+1})))
  | succ n ih =>
    have hf := ih false
    have hg := ih true
    constructor
    change (p s false • μ.prod (rawWord p μ ν n false) +
      p s true • ν.prod (rawWord p μ ν n true)) Set.univ = 1
    simp [hp]

theorem observed_probability (p : Bool → Bool → ℝ≥0∞) (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : ∀ s, p s false + p s true = 1) (w : Bool → ℝ≥0∞)
    (hw : w false + w true = 1) (n : Nat) :
    IsProbabilityMeasure (observedWord p μ ν w n) := by
  have hf := raw_probability p μ ν hp n false
  have hg := raw_probability p μ ν hp n true
  constructor
  simp [observedWord, @IsProbabilityMeasure.measure_univ _ _ _ hf, @IsProbabilityMeasure.measure_univ _ _ _ hg, hw]

theorem null_probability (μ : Measure Y) [IsProbabilityMeasure μ] (n : Nat) :
    IsProbabilityMeasure (nullWord μ n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac (PUnit.unit : PUnit.{u+1})))
  | succ n ih => exact inferInstanceAs (IsProbabilityMeasure (μ.prod (nullWord μ n)))

theorem transition_normalized (a q : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : Bool) :
    transition a q s false + transition a q s true = 1 := by
  cases s with
  | false =>
    change ENNReal.ofReal (1-a) + ENNReal.ofReal a = 1
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ha1) ha, sub_add_cancel, ENNReal.ofReal_one]
  | true =>
    change ENNReal.ofReal (1-q) + ENNReal.ofReal q = 1
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq, sub_add_cancel, ENNReal.ofReal_one]

theorem stationary_normalized (a q : ℝ) (ha : 0 ≤ a) (hq1 : q < 1) :
    stationary a q false + stationary a q true = 1 := by
  have hp := sub_pos.mpr hq1
  have hd := add_pos_of_pos_of_nonneg hp ha
  change ENNReal.ofReal ((1-q)/(1-q+a)) + ENNReal.ofReal (a/(1-q+a)) = 1
  rw [← ENNReal.ofReal_add (div_nonneg hp.le hd.le) (div_nonneg ha hd.le),
    ← add_div, div_self hd.ne', ENNReal.ofReal_one]

theorem geometric_hmm_probability (a q : ℝ) (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1) (n : Nat) :
    IsProbabilityMeasure (observedWord (transition a q) μ ν (stationary a q) n) :=
  observed_probability _ μ ν (transition_normalized a q ha ha1 hq hq1.le) _
    (stationary_normalized a q ha hq1) n

theorem geometric_hmm_ac (a q : ℝ) (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ν ≪ μ) (n : Nat) :
    observedWord (transition a q) μ ν (stationary a q) n ≪ nullWord μ n := by
  rw [observed_rn (transition a q) μ ν h (stationary a q) n]
  exact withDensity_absolutelyContinuous _ _


omit [MeasurableSpace Y] in
/-- Weight of the all-background path bounds the conditional raw likelihood. -/
theorem background_bound (p : Bool → Bool → ℝ≥0∞) (r : Y → ℝ≥0∞)
    (n : Nat) (x : Word Y n) : (p false false)^n ≤ density p r n false x := by
  induction n with
  | zero => simp [density]
  | succ n ih =>
    rcases x with ⟨y, z⟩
    change (p false false)^(n+1) ≤ p false false * density p r n false z +
      p false true * (r y * density p r n true z)
    rw [pow_succ']
    exact (mul_le_mul_right (ih z) _).trans le_self_add

omit [MeasurableSpace Y] in
theorem observed_background_bound (p : Bool → Bool → ℝ≥0∞) (r : Y → ℝ≥0∞)
    (w : Bool → ℝ≥0∞) (n : Nat) (x : Word Y n) :
    w false * (p false false)^n ≤ observedDensity p r w n x := by
  exact (mul_le_mul_right (background_bound p r n x) _).trans le_self_add

theorem geometric_hmm_reverse_ac (a q : ℝ) (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ν ≪ μ)
    (ha : 0 ≤ a) (ha1 : a < 1) (hq1 : q < 1) (n : Nat) :
    nullWord μ n ≪ observedWord (transition a q) μ ν (stationary a q) n := by
  rw [observed_rn (transition a q) μ ν h (stationary a q) n]
  refine withDensity_absolutelyContinuous'
    (observedDensity_measurable _ (Measure.measurable_rnDeriv ν μ) _ _).aemeasurable ?_
  have hq : 0 < 1-q := sub_pos.mpr hq1
  have hden : 0 < 1-q+a := add_pos_of_pos_of_nonneg hq ha
  have hw : 0 < stationary a q false := ENNReal.ofReal_pos.mpr (div_pos hq hden)
  have ht : 0 < transition a q false false := ENNReal.ofReal_pos.mpr (sub_pos.mpr ha1)
  exact Filter.Eventually.of_forall fun x =>
    ne_of_gt ((pos_iff_ne_zero.mpr (mul_ne_zero hw.ne' (pow_ne_zero _ ht.ne'))).trans_le (observed_background_bound _ _ _ _ x))
end RareRawRN
