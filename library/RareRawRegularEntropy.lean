module

public import RareEntropyRegularEndpoint
public import RarePhysicalReverseEntropyUniform
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace RareEntropyRegular
open RareRawRN RarePhysicalMultiplier
variable {Y : Type*} [MeasurableSpace Y]

theorem regular_emission_only (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hAC : ν ≪ μ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hAi₂ : Integrable (fun y => (multiplier 0 q μ ν y)^2) μ)
    (hM₂ : (∫ y, (multiplier 0 q μ ν y)^2 ∂μ) < 1) :
    let m₂ := ∫ y, (multiplier 0 q μ ν y)^2 ∂μ
    ∃ d : ℝ → ℝ, (∀ a ≥ 0, a ≤ q → a+q < 1 →
      Tendsto (fun n : ℕ =>
        let Q := nullWord μ n
        let P := observedWord (transition a q) μ ν (stationary a q) n
        (∫ w, -Real.log ((P.rnDeriv Q w).toReal) ∂Q)/(n:ℝ))
        atTop (𝓝 (d a)) ∧ (2*a ≤ 1-q → ∀ n : ℕ,
        let Q := nullWord μ n
        let P := observedWord (transition a q) μ ν (stationary a q) n
        |(∫ w, -Real.log ((P.rnDeriv Q w).toReal) ∂Q)-(n:ℝ)*d a| ≤ 19*a/(1-q))) ∧
      Tendsto (fun a => d a/a^2) (𝓝[>] (0:ℝ))
        (𝓝 ((1+q)*(m₂-q^2)/(2*q^2*(1-q)*(1-m₂)))) := by
  dsimp only
  let muInf : Measure (ℕ → Y) := Measure.infinitePi (fun (_ : ℕ) => μ)
  let L := multiplier 0 q μ ν
  let A (i : ℕ) (w : ℕ → Y) := L (w i)
  let d := fun a : ℝ => -Real.log (1-a) -
    ExcursionPhysicalLambda.stationaryRate muInf (fun i w => (1-a)⁻¹*A i w)
      (RareRawHMM.parameter a q)
  have mL : Measurable L := multiplier_measurable 0 q μ ν
  have hm (i : ℕ) : Measurable (A i) := mL.comp (measurable_pi_apply i)
  have hn (i : ℕ) (w : ℕ → Y) : 0 ≤ A i w := multiplier_nonnegative 0 q μ ν zero_lt_one hq.le _
  have hmap (i : ℕ) : Measure.map (A i) muInf = Measure.map L μ := by
    change Measure.map (L ∘ fun w : ℕ → Y => w i) muInf = _
    rw [← Measure.map_map mL (measurable_pi_apply i), Measure.infinitePi_map_eval]
  have hInd : iIndepFun A muInf := iIndepFun_infinitePi (X := fun _ => L) (fun _ => mL)
  have hμ := multiplier_mean_real 0 q μ ν hAC zero_lt_one hq.le
  have hAi : Integrable (A 0) muInf := by
    apply (integrable_map_measure measurable_id.aestronglyMeasurable (hm 0).aemeasurable).1
    rw [hmap]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable mL.aemeasurable).2 hμ.1
  have hmean : (∫ w, A 0 w ∂muInf) = q := by
    rw [← integral_map (f := fun y : ℝ => y) (hm 0).aemeasurable measurable_id.aestronglyMeasurable,
      hmap, integral_map (f := fun y : ℝ => y) mL.aemeasurable measurable_id.aestronglyMeasurable]
    simpa using hμ.2
  let G : ℝ → ℝ := fun z => z^2
  have mG : Measurable G := measurable_id.pow_const _
  have hA2i : Integrable (fun w => (A 0 w)^2) muInf := by
    change Integrable (G ∘ A 0) muInf
    apply (integrable_map_measure mG.aestronglyMeasurable (hm 0).aemeasurable).1
    rw [hmap]
    exact (integrable_map_measure mG.aestronglyMeasurable mL.aemeasurable).2 hAi₂
  have h₂ : (∫ w, (A 0 w)^2 ∂muInf) = ∫ y, (L y)^2 ∂μ := by
    change (∫ w, G (A 0 w) ∂muInf) = ∫ y, G (L y) ∂μ
    rw [← integral_map (hm 0).aemeasurable mG.aestronglyMeasurable,hmap,
      integral_map mL.aemeasurable mG.aestronglyMeasurable]
  refine ⟨d,?_,actual_regular_reverse_rate muInf A hm hn hInd
    (fun j => (hmap j).trans (hmap 0).symm) hAi hA2i hq hq1 hM₂ hmean h₂⟩
  intro a ha haq hsub
  let B : ℕ → (ℕ → Y) → ℝ := fun i w => (1-a)⁻¹*A i w
  have ha1 : a < 1 := by linarith
  have hBm i : Measurable (B i) := measurable_const.mul (hm i)
  have hBn i w : 0 ≤ B i w := mul_nonneg (inv_nonneg.mpr (sub_pos.mpr ha1).le) (hn i w)
  have hiB : iIndepFun B muInf :=
    hInd.comp (fun _ z => (1-a)⁻¹*z) (fun _ => measurable_const.mul measurable_id)
  have hdB j : Measure.map (B j) muInf = Measure.map (multiplier a q μ ν) μ := by
    let f : ℝ → ℝ := fun z => (1-a)⁻¹*z
    have hf : Measurable f := measurable_const.mul measurable_id
    have he : f ∘ L = multiplier a q μ ν := by
      funext y
      simp [L,f,multiplier,div_eq_mul_inv]
      ac_rfl
    change Measure.map (f ∘ A j) muInf = _
    rw [← Measure.map_map hf (hm j), hmap j,Measure.map_map hf mL,he]
  exact ⟨RareRawStationaryJoin.actual_reverse_entropy_rate muInf μ ν hAC ha hq haq hsub B hBm hBn hiB hdB,
    fun hh => RareRawStationaryJoin.actual_reverse_entropy_uniform muInf μ ν hAC ha hq haq hsub hh B hBm hBn hiB hdB⟩

end RareEntropyRegular
