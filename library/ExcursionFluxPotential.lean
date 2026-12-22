module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace ExcursionFluxPotential
variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def upKernel (F : Measure ℝ) (u : ℝ) : ℝ≥0∞ :=
  if u ≤ 0 then F (Ioi (-u)) else 0
noncomputable def downKernel (F : Measure ℝ) (u : ℝ) : ℝ≥0∞ :=
  if 0 < u then F (Iic (-u)) else 0

theorem cross_up (μ : Measure Ω) [IsFiniteMeasure μ] (U W : Ω → ℝ)
    (hU : Measurable U) (hW : Measurable W) (hi : U ⟂ᵢ[μ] W) :
    μ {x | U x ≤ 0 ∧ 0 < U x + W x} =
      ∫⁻ u, upKernel (μ.map W) u ∂(μ.map U) := by
  let L : Set (ℝ × ℝ) := {x | x.1 ≤ 0 ∧ 0 < x.1 + x.2}
  have hL : MeasurableSet L := by
    change MeasurableSet ({x : ℝ × ℝ | x.1 ≤ 0} ∩ {x : ℝ × ℝ | 0 < x.1 + x.2})
    exact (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
  change μ ((fun x => (U x,W x)) ⁻¹' L) = _
  rw [← Measure.map_apply (hU.prodMk hW) hL,
    hi.map_prod_eq_prod_map_map hU.aemeasurable hW.aemeasurable, Measure.prod_apply hL]
  apply lintegral_congr
  intro u
  unfold upKernel
  by_cases hu : u ≤ 0
  · rw [ite_eq_left hu]
    congr 1
    ext w
    change (u ≤ 0 ∧ 0 < u+w) ↔ -u < w
    constructor
    · intro h; linarith [h.2]
    · intro h; exact ⟨hu, by linarith⟩
  · rw [ite_eq_right hu]
    have he : Prod.mk u ⁻¹' L = ∅ := by
      ext w
      change (u ≤ 0 ∧ 0 < u+w) ↔ w ∈ (∅ : Set ℝ)
      simp [hu]
    rw [he, measure_empty]

theorem cross_down (μ : Measure Ω) [IsFiniteMeasure μ] (U W : Ω → ℝ)
    (hU : Measurable U) (hW : Measurable W) (hi : U ⟂ᵢ[μ] W) :
    μ {x | 0 < U x ∧ U x + W x ≤ 0} =
      ∫⁻ u, downKernel (μ.map W) u ∂(μ.map U) := by
  let L : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ x.1 + x.2 ≤ 0}
  have hL : MeasurableSet L := by
    change MeasurableSet ({x : ℝ × ℝ | 0 < x.1} ∩ {x : ℝ × ℝ | x.1 + x.2 ≤ 0})
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
  change μ ((fun x => (U x,W x)) ⁻¹' L) = _
  rw [← Measure.map_apply (hU.prodMk hW) hL,
    hi.map_prod_eq_prod_map_map hU.aemeasurable hW.aemeasurable, Measure.prod_apply hL]
  apply lintegral_congr
  intro u
  unfold downKernel
  by_cases hu : 0 < u
  · rw [ite_eq_left hu]
    congr 1
    ext w
    change (0 < u ∧ u+w ≤ 0) ↔ w ≤ -u
    constructor
    · intro h; linarith [h.2]
    · intro h; exact ⟨hu, by linarith⟩
  · rw [ite_eq_right hu]
    have he : Prod.mk u ⁻¹' L = ∅ := by
      ext w
      change (0 < u ∧ u+w ≤ 0) ↔ w ∈ (∅ : Set ℝ)
      simp [hu]
    rw [he, measure_empty]

/-- Sum the nonnegative crossing laws separately before taking any signed
difference. The potential may have infinite total mass. -/
theorem summed_crossings (μ : Measure Ω) [IsFiniteMeasure μ] (U W : ℕ → Ω → ℝ)
    (hU : ∀ n, Measurable (U n)) (hW : ∀ n, Measurable (W n))
    (hi : ∀ n, U n ⟂ᵢ[μ] W n) (F : Measure ℝ) (hF : ∀ n, μ.map (W n) = F) :
    (∑' n, μ {x | U n x ≤ 0 ∧ 0 < U n x + W n x}) =
      ∫⁻ u, upKernel F u ∂(Measure.sum (fun n => μ.map (U n))) ∧
    (∑' n, μ {x | 0 < U n x ∧ U n x + W n x ≤ 0}) =
      ∫⁻ u, downKernel F u ∂(Measure.sum (fun n => μ.map (U n))) := by
  constructor
  · rw [lintegral_sum_measure]
    exact tsum_congr (fun n => by rw [cross_up μ _ _ (hU n) (hW n) (hi n), hF n])
  · rw [lintegral_sum_measure]
    exact tsum_congr (fun n => by rw [cross_down μ _ _ (hU n) (hW n) (hi n), hF n])

end ExcursionFluxPotential
