module

public import ExcursionForcedAverage
public import ExcursionIntegerResidual
public import ExcursionTerminalCorrection
public import ExcursionManuscriptCoupling

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.Operator
namespace ExcursionPhysicalLambda
open ExcursionNonlinearStationary

noncomputable def stationaryRate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ x, Real.log (1+ExcursionManuscriptCoupling.stationaryY A t x) ∂μ

theorem stationaryRate_eq_unshifted {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x, Real.log (1+limit t (fun i => A i x)) ∂μ) = stationaryRate μ A t := by
  unfold stationaryRate ExcursionManuscriptCoupling.stationaryY
  let Y : Ω → ℝ := fun x => limit t (fun i => A i x)
  let Z : Ω → ℝ := fun x => limit t (fun i => A (i+1) x)
  let g : ℝ → ℝ := fun z => Real.log (1+z)
  have hY : Measurable Y := limit_measurable ht A hA ha
  have hZ : Measurable Z := limit_measurable ht (fun i => A (i+1)) (fun i => hA (i+1))
    (fun i => ha (i+1))
  have hg : Measurable g := Real.measurable_log.comp (measurable_const.add measurable_id)
  change (∫ x, g (Y x) ∂μ) = ∫ x, g (Z x) ∂μ
  rw [← integral_map hY.aemeasurable hg.aestronglyMeasurable,
    nonlinear_shift_law μ ht A hA ha hi hd, integral_map hZ.aemeasurable hg.aestronglyMeasurable]

end ExcursionPhysicalLambda

namespace ExcursionPhysicalLambda
open ExcursionTerminalCorrection ExcursionNonlinearStationary

/-- For each positive physical parameter t≤1 this is the actual
almost-sure top exponent in the induced ℓ∞ operator norm. -/
theorem actual_top_lyapunov {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1:ℝ)))
    {κ : ℝ} (hκ : 0 < κ) (hI : Integrable (fun x => (A 0 x)^κ) μ)
    (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    ∀ᵐ x ∂μ, Tendsto (fun n => growth (Real.sqrt t) (fun i => A i x) n)
      atTop (𝓝 (stationaryRate μ A t)) := by
  let p := min (κ/2) 1
  have hp : 0 < p := lt_min (half_pos hκ) zero_lt_one
  have hp1 : p ≤ 1 := min_le_right _ _
  have hpκ : p < κ := (min_le_left _ _).trans_lt (half_lt_self hκ)
  have hsub := ExcursionStrictMoment.subroot (A 0) (hA 0) (ha 0) hnot hp hpκ hI hroot
  let g : ℝ → ℝ := fun a => a^p
  have hg : Measurable g := measurable_id.pow_const p
  have hInt (i : ℕ) : Integrable (fun x => (A i x)^p) μ := by
    change Integrable (g ∘ A i) μ
    have h₀ := (integrable_map_measure hg.aestronglyMeasurable (hA 0).aemeasurable).2 hsub.1
    rw [← hd i] at h₀
    exact (integrable_map_measure hg.aestronglyMeasurable (hA i).aemeasurable).1 h₀
  have hMean (i : ℕ) : (∫ x, (A i x)^p ∂μ) = ∫ x, (A 0 x)^p ∂μ := by
    change (∫ x, g (A i x) ∂μ) = ∫ x, g (A 0 x) ∂μ
    rw [← integral_map (hA i).aemeasurable hg.aestronglyMeasurable, hd i,
      integral_map (hA 0).aemeasurable hg.aestronglyMeasurable]
  have hLog (i : ℕ) : Integrable (fun x => Real.log (1+A i x)) μ :=
    log_integrable_of_power μ (A i) (hA i) (ha i) hp (hInt i)
  have htt : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have ha0 : (0:ℝ) ≤ ∫ x, (A 0 x)^p ∂μ := integral_nonneg fun x => Real.rpow_nonneg (ha 0 x) _
  have hlim := ExcursionLogWindows.ae_forced_average μ A hA ha hi hd hLog
    hp hp1 ha0 hsub.2 hInt hMean htt (Real.sqrt_nonneg t)
  rw [stationaryRate_eq_unshifted μ A hA ha hi hd htt] at hlim
  exact ae_growth_of_forced_average μ A hA ha hd ht hp (hInt 0) hlim

open scoped Classical in
/-- The actual operator-norm Lyapunov exponent at positive moment root one,
together with the exact nonarithmetic singular coefficient at that root. -/
theorem actual_top_root_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1:ℝ)))
    (hI : Integrable (A 0) μ) (hroot : (∫ x, A 0 x ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c)) :
    (∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ x ∂μ,
        Tendsto (fun n => growth (Real.sqrt t) (fun i => A i x) n) atTop (𝓝 (stationaryRate μ A t))) ∧
    (Tendsto (fun t => stationaryRate μ A t / (t * Real.log t⁻¹)) (𝓝[>] 0)
      (𝓝 (if Integrable (fun x => A 0 x * Real.log (A 0 x)) μ then
        1 / (∫ x, A 0 x * Real.log (A 0 x) ∂μ) else 0))) := by
  refine ⟨?_, ExcursionIntegerResidual.actual_root_one μ A hA ha hi hd hnot hI hroot hna⟩
  intro t ht
  apply actual_top_lyapunov μ A hA ha hi hd hnot (κ := 1) zero_lt_one ?_ ?_ ht
  · simpa only [Real.rpow_one] using hI
  · simpa only [Real.rpow_one] using hroot

end ExcursionPhysicalLambda
