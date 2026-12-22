module

public import RareExtremeRisk
public import RareRawRN

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory ENNReal Topology
namespace RareRawExtremeRisk
open RareRawRN RareRandomizedRiskTransfer

def trim {Y : Type*} : (n : ℕ) → Word Y (n+1) → Word Y n
  | 0 => fun _ => PUnit.unit
  | n+1 => Prod.map id (trim n)

theorem measurable_trim {Y : Type*} [MeasurableSpace Y] (n : ℕ) :
    Measurable (@trim Y n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_id.prodMap ih

theorem map_trim_null {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsProbabilityMeasure μ] (n : ℕ) :
    (nullWord μ (n+1)).map (trim n) = nullWord μ n := by
  induction n with
  | zero =>
    let := null_probability μ 1
    change (nullWord μ 1).map (fun _ => PUnit.unit) = Measure.dirac PUnit.unit
    rw [Measure.map_const]
    simp
  | succ n ih =>
    let := null_probability μ (n+1)
    change (μ.prod (nullWord μ (n+1))).map (Prod.map id (trim n)) =
      μ.prod (nullWord μ n)
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_trim n),Measure.map_id,ih]

theorem map_trim_raw {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : Bool → Bool → ℝ≥0∞) (hp : ∀ s, p s false + p s true = 1) (n : ℕ) (s : Bool) :
    (rawWord p μ ν (n+1) s).map (trim n) = rawWord p μ ν n s := by
  induction n generalizing s with
  | zero =>
    let := raw_probability p μ ν hp 1 s
    change (rawWord p μ ν 1 s).map (fun _ => PUnit.unit) = Measure.dirac PUnit.unit
    rw [Measure.map_const]
    simp
  | succ n ih =>
    let := raw_probability p μ ν hp (n+1) false
    let := raw_probability p μ ν hp (n+1) true
    change (p s false • μ.prod (rawWord p μ ν (n+1) false) +
      p s true • ν.prod (rawWord p μ ν (n+1) true)).map (Prod.map id (trim n)) =
      p s false • μ.prod (rawWord p μ ν n false) + p s true • ν.prod (rawWord p μ ν n true)
    have hm : Measurable (Prod.map (id : Y → Y) (@trim Y n)) :=
      measurable_id.prodMap (measurable_trim n)
    rw [Measure.map_add _ _ hm,Measure.map_smul,Measure.map_smul,
      ← Measure.map_prod_map _ _ measurable_id (measurable_trim n),
      ← Measure.map_prod_map _ _ measurable_id (measurable_trim n),
      Measure.map_id,Measure.map_id,ih false,ih true] <;> exact hm.aemeasurable

theorem map_trim_observed {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : Bool → Bool → ℝ≥0∞) (hp : ∀ s, p s false + p s true = 1)
    (w : Bool → ℝ≥0∞) (n : ℕ) :
    (observedWord p μ ν w (n+1)).map (trim n) = observedWord p μ ν w n := by
  unfold observedWord
  rw [Measure.map_add _ _ (measurable_trim n),Measure.map_smul,Measure.map_smul,
    map_trim_raw μ ν p hp n false,map_trim_raw μ ν p hp n true] <;> exact (measurable_trim n).aemeasurable

theorem raw_risk_antitone {Y Θ : Type*} [MeasurableSpace Y] [Nonempty Θ]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : Θ → Bool → Bool → ℝ≥0∞) (w : Θ → Bool → ℝ≥0∞)
    (hp : ∀ t s, p t s false + p t s true = 1)
    (hw : ∀ t, w t false + w t true = 1) :
    Antitone (fun n => value (nullWord μ n) (fun t => observedWord (p t) μ ν (w t) n)) := by
  apply antitone_nat_of_succ_le
  intro n
  let := null_probability μ n
  let := null_probability μ (n+1)
  let : ∀ t, IsProbabilityMeasure (observedWord (p t) μ ν (w t) n) :=
    fun t => observed_probability (p t) μ ν (hp t) (w t) (hw t) n
  let : ∀ t, IsProbabilityMeasure (observedWord (p t) μ ν (w t) (n+1)) :=
    fun t => observed_probability (p t) μ ν (hp t) (w t) (hw t) (n+1)
  exact RareExtremeRisk.value_decreases_under_prefix _ _ _ _ _ (measurable_trim n)
    (map_trim_null μ n) (fun t => map_trim_observed μ ν (p t) (hp t) (w t) n)


theorem raw_extreme_limits {Y Θ ι : Type*} [MeasurableSpace Y] [Nonempty Θ]
    {l : Filter ι}
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : ι → Θ → Bool → Bool → ℝ≥0∞) (w : ι → Θ → Bool → ℝ≥0∞)
    (hp : ∀ a t s, p a t s false + p a t s true = 1)
    (hw : ∀ a t, w a t false + w a t true = 1)
    (ρ : ι → ℝ) (n : ι → ℕ) (r : ℝ → ℝ) (hρ : ∀ᶠ a in l, 0 < ρ a) :
    let R := fun a m => value (nullWord μ m) (fun t => observedWord (p a t) μ ν (w a t) m)
    (∀ T > 0, Tendsto (fun a => R a ⌊T/(ρ a)⌋₊) l (𝓝 (r T))) →
    ((Tendsto (fun a => (n a:ℝ)*ρ a) l (𝓝 0)) →
      Tendsto r (𝓝[>] (0:ℝ)) (𝓝 1) →
      Tendsto (fun a => R a (n a)) l (𝓝 1)) ∧
    ((Tendsto (fun a => (n a:ℝ)*ρ a) l atTop) →
      Tendsto r atTop (𝓝 0) →
      Tendsto (fun a => R a (n a)) l (𝓝 0)) := by
  dsimp only
  intro hf
  let R := fun a m => value (nullWord μ m) (fun t => observedWord (p a t) μ ν (w a t) m)
  have hm (a : ι) : Antitone (R a) := raw_risk_antitone μ ν (p a) (w a) (hp a) (hw a)
  have hb (a : ι) (m : ℕ) : R a m ∈ Set.Icc (0:ℝ) 1 := by
    let := null_probability μ m
    let : ∀ t, IsProbabilityMeasure (observedWord (p a t) μ ν (w a t) m) :=
      fun t => observed_probability (p a t) μ ν (hp a t) (w a t) (hw a t) m
    exact RareExtremeRisk.value_in_unit _ _
  exact ⟨fun hn hr => RareExtremeRisk.zero_exposure ρ n R r hρ hm
      (fun a m => (hb a m).2) hn hf hr,
    fun hn hr => RareExtremeRisk.infinite_exposure ρ n R r hρ hm
      (fun a m => (hb a m).1) hn hf hr⟩

end RareRawExtremeRisk
