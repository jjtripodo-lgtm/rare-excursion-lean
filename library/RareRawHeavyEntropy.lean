module

public import Mathlib.Probability.Independence.InfinitePi
public import RareEntropyHeavy
public import RarePhysicalReverseEntropyUniform

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace RareEntropyHeavy
open RareRawRN RarePhysicalMultiplier
variable {Y : Type*} [MeasurableSpace Y]

theorem raw_heavy_reverse_rate {Ω : Type*} [MeasurableSpace Ω]
    (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hAC : ν ≪ μ)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (A : ℕ → Ω → ℝ)
    (hAm : ∀ j, Measurable (A j)) (hAn : ∀ j w, 0 ≤ A j w)
    (hi : iIndepFun A ν₀)
    (hd : ∀ j, Measure.map (A j) ν₀ = Measure.map (multiplier 0 q μ ν) μ)
    (hnot : ¬ (A 0 =ᵐ[ν₀] fun _ => (1:ℝ)))
    {k : ℝ} (hk1 : 1 < k) (hk2 : k < 2)
    (hki : Integrable (fun w => (A 0 w)^k) ν₀)
    (hroot : (∫ w, (A 0 w)^k ∂ν₀) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ w ∂ν₀, 0 < A 0 w → Real.log (A 0 w) ∈ AddSubgroup.zmultiples c))
    (hL : Integrable (fun w => (A 0 w)^k * Real.log (A 0 w)) ν₀) :
    let Δ := ∫ w, ExcursionIncrement.inc k (ExcursionPerpetuityAtRoot.perpetuity A w-1) ∂ν₀
    let M := ∫ w, (A 0 w)^k * Real.log (A 0 w) ∂ν₀
    let C := (1-q)/q
    ∃ d : ℝ → ℝ, (∀ a ≥ 0, a ≤ q → a+q < 1 →
      Tendsto (fun n : ℕ =>
        let Q := nullWord μ n
        let P := observedWord (transition a q) μ ν (stationary a q) n
        (∫ w, -Real.log ((P.rnDeriv Q w).toReal) ∂Q)/(n:ℝ))
        atTop (𝓝 (d a)) ∧ (2*a ≤ 1-q → ∀ n : ℕ,
        let Q := nullWord μ n
        let P := observedWord (transition a q) μ ν (stationary a q) n
        |(∫ w, -Real.log ((P.rnDeriv Q w).toReal) ∂Q)-(n:ℝ)*d a| ≤ 19*a/(1-q))) ∧
      Tendsto (fun a => d a/a^k) (𝓝[>] (0:ℝ)) (𝓝 (-(Real.pi/Real.sin (Real.pi*k))*C^k*Δ^2/(k*M))) := by
  dsimp only
  let d := fun a : ℝ => -Real.log (1-a) -
    ExcursionPhysicalLambda.stationaryRate ν₀ (fun i w => (1-a)⁻¹ * A i w) (RareRawHMM.parameter a q)
  have hμ := multiplier_mean_real 0 q μ ν hAC zero_lt_one hq.le
  have hAi : Integrable (A 0) ν₀ := by
    apply (integrable_map_measure measurable_id.aestronglyMeasurable (hAm 0).aemeasurable).1
    rw [hd 0]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      (multiplier_measurable 0 q μ ν).aemeasurable).2 hμ.1
  have hmean : (∫ w, A 0 w ∂ν₀) = q := by
    rw [← integral_map (f := fun y : ℝ => y) (hAm 0).aemeasurable measurable_id.aestronglyMeasurable,
      hd 0, integral_map (f := fun y : ℝ => y) (multiplier_measurable 0 q μ ν).aemeasurable measurable_id.aestronglyMeasurable]
    simpa using hμ.2
  refine ⟨d,?_,actual_heavy_reverse_rate ν₀ A hAm hAn hi
    (fun j => (hd j).trans (hd 0).symm) hnot hAi hmean hq hq1 hk1 hk2 hki hroot hna hL⟩
  intro a ha haq hsub
  let B : ℕ → Ω → ℝ := fun i w => (1-a)⁻¹ * A i w
  have ha1 : a < 1 := by linarith
  have hBm i : Measurable (B i) := measurable_const.mul (hAm i)
  have hBn i w : 0 ≤ B i w := mul_nonneg (inv_nonneg.mpr (sub_pos.mpr ha1).le) (hAn i w)
  have hiB : iIndepFun B ν₀ :=
    hi.comp (fun _ z => (1-a)⁻¹*z) (fun _ => measurable_const.mul measurable_id)
  have hdB j : Measure.map (B j) ν₀ = Measure.map (multiplier a q μ ν) μ := by
    let f : ℝ → ℝ := fun z => (1-a)⁻¹*z
    have hf : Measurable f := measurable_const.mul measurable_id
    have he : f ∘ multiplier 0 q μ ν = multiplier a q μ ν := by
      funext y
      simp [f,multiplier,div_eq_mul_inv]
      ac_rfl
    change Measure.map (f ∘ A j) ν₀ = _
    rw [← Measure.map_map hf (hAm j), hd j,
      Measure.map_map hf (multiplier_measurable 0 q μ ν), he]
  exact ⟨RareRawStationaryJoin.actual_reverse_entropy_rate ν₀ μ ν hAC ha hq haq hsub B hBm hBn hiB hdB,
    fun hh => RareRawStationaryJoin.actual_reverse_entropy_uniform ν₀ μ ν hAC ha hq haq hsub hh B hBm hBn hiB hdB⟩

theorem heavy_emission_only (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hAC : ν ≪ μ)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {k : ℝ} (hk1 : 1 < k) (hk2 : k < 2)
    (hki : Integrable (fun y => (multiplier 0 q μ ν y)^k) μ)
    (hroot : (∫ y, (multiplier 0 q μ ν y)^k ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ y ∂μ, 0 < multiplier 0 q μ ν y →
        Real.log (multiplier 0 q μ ν y) ∈ AddSubgroup.zmultiples c))
    (hL : Integrable (fun y => (multiplier 0 q μ ν y)^k * Real.log (multiplier 0 q μ ν y)) μ) :
    let muInf : Measure (ℕ → Y) := Measure.infinitePi (fun (_ : ℕ) => μ)
    let A (i : ℕ) (w : ℕ → Y) := multiplier 0 q μ ν (w i)
    let Δ := ∫ w, ExcursionIncrement.inc k (ExcursionPerpetuityAtRoot.perpetuity A w-1) ∂muInf
    let M := ∫ y, (multiplier 0 q μ ν y)^k * Real.log (multiplier 0 q μ ν y) ∂μ
    let C := (1-q)/q
    ∃ d : ℝ → ℝ, (∀ a ≥ 0, a ≤ q → a+q < 1 →
      Tendsto (fun n : ℕ =>
        let Q := nullWord μ n
        let P := observedWord (transition a q) μ ν (stationary a q) n
        (∫ w, -Real.log ((P.rnDeriv Q w).toReal) ∂Q)/(n:ℝ))
        atTop (𝓝 (d a)) ∧ (2*a ≤ 1-q → ∀ n : ℕ,
        let Q := nullWord μ n
        let P := observedWord (transition a q) μ ν (stationary a q) n
        |(∫ w, -Real.log ((P.rnDeriv Q w).toReal) ∂Q)-(n:ℝ)*d a| ≤ 19*a/(1-q))) ∧
      Tendsto (fun a => d a/a^k) (𝓝[>] (0:ℝ)) (𝓝 (-(Real.pi/Real.sin (Real.pi*k))*C^k*Δ^2/(k*M))) := by
  dsimp only
  let muInf : Measure (ℕ → Y) := Measure.infinitePi (fun (_ : ℕ) => μ)
  let L := multiplier 0 q μ ν
  let A (i : ℕ) (w : ℕ → Y) := L (w i)
  have mL : Measurable L := multiplier_measurable 0 q μ ν
  have hm (i : ℕ) : Measurable (A i) := mL.comp (measurable_pi_apply i)
  have hn (i : ℕ) (w : ℕ → Y) : 0 ≤ A i w := multiplier_nonnegative 0 q μ ν zero_lt_one hq.le _
  have hmap (i : ℕ) : Measure.map (A i) muInf = Measure.map L μ := by
    change Measure.map (L ∘ fun w : ℕ → Y => w i) muInf = _
    rw [← Measure.map_map mL (measurable_pi_apply i), Measure.infinitePi_map_eval]
  have hInd : iIndepFun A muInf := iIndepFun_infinitePi (X := fun _ => L) (fun _ => mL)
  have hnot : ¬ (A 0 =ᵐ[muInf] fun _ => (1:ℝ)) := by
    intro hn
    have hp := (multiplier_mean_real 0 q μ ν hAC zero_lt_one hq.le).2
    have h := show (∫ w, A 0 w ∂muInf) = 1 by rw [integral_congr_ae hn,integral_const]; simp
    rw [← integral_map (f := fun z : ℝ => z) (hm 0).aemeasurable measurable_id.aestronglyMeasurable,
      hmap, integral_map (f := fun z : ℝ => z) mL.aemeasurable measurable_id.aestronglyMeasurable] at h
    have h' : q = 1 := (by simpa [L] using hp.symm : q = ∫ y, L y ∂μ).trans h
    exact hq1.ne h'
  let G : ℝ → ℝ := fun a => a^k
  let T : ℝ → ℝ := fun a => a^k*Real.log a
  have mg : Measurable G := measurable_id.pow_const _
  have mt : Measurable T := mg.mul Real.measurable_log
  have hiA : Integrable (fun w => (A 0 w)^k) muInf := by
    change Integrable (G ∘ A 0) muInf
    apply (integrable_map_measure mg.aestronglyMeasurable (hm 0).aemeasurable).1
    rw [hmap]
    exact (integrable_map_measure mg.aestronglyMeasurable mL.aemeasurable).2 hki
  have hAR : (∫ w, (A 0 w)^k ∂muInf) = 1 := by
    change (∫ w, G (A 0 w) ∂muInf) = _
    rw [← integral_map (hm 0).aemeasurable mg.aestronglyMeasurable,hmap,
      integral_map mL.aemeasurable mg.aestronglyMeasurable]
    exact hroot
  have hAL : Integrable (fun w => (A 0 w)^k * Real.log (A 0 w)) muInf := by
    change Integrable (T ∘ A 0) muInf
    apply (integrable_map_measure mt.aestronglyMeasurable (hm 0).aemeasurable).1
    rw [hmap]
    exact (integrable_map_measure mt.aestronglyMeasurable mL.aemeasurable).2 hL
  have hAT : (∫ w, (A 0 w)^k * Real.log (A 0 w) ∂muInf) = ∫ y, (L y)^k * Real.log (L y) ∂μ := by
    change (∫ w, T (A 0 w) ∂muInf) = ∫ y, T (L y) ∂μ
    rw [← integral_map (hm 0).aemeasurable mt.aestronglyMeasurable,hmap,
      integral_map mL.aemeasurable mt.aestronglyMeasurable]
  have hAN : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ w ∂muInf, 0 < A 0 w → Real.log (A 0 w) ∈ AddSubgroup.zmultiples c) := by
    intro c hc hh
    let S : Set ℝ := {x | 0 < x → Real.log x ∈ AddSubgroup.zmultiples c}
    have hS : MeasurableSet S := by
      have hm : MeasurableSet ((AddSubgroup.zmultiples c : AddSubgroup ℝ) : Set ℝ) := by
        apply Set.Countable.measurableSet
        change (Set.range fun m : ℤ => m • c).Countable
        exact Set.countable_range _
      have hE : S = (Ioi (0:ℝ))ᶜ ∪ Real.log ⁻¹' ((AddSubgroup.zmultiples c : AddSubgroup ℝ) : Set ℝ) := by
        ext x
        simp [S,imp_iff_not_or]
      rw [hE]
      exact measurableSet_Ioi.compl.union (Real.measurable_log hm)
    have hh' : ∀ᵐ z ∂Measure.map (A 0) muInf, z ∈ S :=
      (ae_map_iff (hm 0).aemeasurable hS).2 hh
    rw [hmap] at hh'
    exact hna c hc ((ae_map_iff mL.aemeasurable hS).1 hh')
  have H := raw_heavy_reverse_rate muInf μ ν hAC hq hq1 A hm hn hInd hmap hnot hk1 hk2 hiA hAR hAN hAL
  dsimp only at H
  rw [hAT] at H
  exact H

end RareEntropyHeavy
