module

public import ExcursionNFMarginal
public import ExcursionNFGap
public import ExcursionNFFixedTail
public import ExcursionStationaryTail
public import ExcursionActualProfile

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Classical
namespace ExcursionNF
open ExcursionManuscriptCoupling ExcursionPerpetuityAtRoot
open RareExcursionComposition

noncomputable def tailConst {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Ω → ℝ) (κ : ℝ) :=
  if Integrable (fun ω => (A 0 ω)^κ * Real.log (A 0 ω)) μ
  then (∫ ω, ExcursionIncrement.inc κ (perpetuity A ω-1) ∂μ) /
    (κ * ∫ ω, (A 0 ω)^κ * Real.log (A 0 ω) ∂μ)
  else 0

noncomputable def profile {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Ω → ℝ) (κ : ℝ) (n : ℕ) (y : ℝ) :=
  ∫ a, tailConst μ A κ * y^(-κ) * (max (
    RareExcursionComposition.prod (fun j => A j a) n -
      y*sum (fun j => A j a) n) 0)^κ ∂μ

/-- Stationary tails from the profile convergence only. All iid and stationary
couplings and the fixed-depth limits are constructed on the original law. -/
theorem actual_stationary_tail_of_profile {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))) {κ p : ℝ} (hk : 0 < κ)
    (hp : κ/2 < p) (hpk : p < κ)
    (hki : Integrable (fun x => (A 0 x)^κ) μ) (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c))
    (L : Filter I) [L.IsCountablyGenerated] (t : I → ℝ)
    (ht : Tendsto t L (𝓝 0)) (hT : ∀ᶠ i in L, t i ∈ Ioc (0:ℝ) 1)
    {x : ℝ} (hx : 0 < x) (F : ℝ → ℝ) (hF : ContinuousAt F x)
    (hprof : ∀ y > 0, Tendsto (fun n => profile μ A κ n y) atTop (𝓝 (F y))) :
    Tendsto (fun i => (μ {z | x < stationaryY A (t i) z}).toReal / (t i)^κ) L
      (𝓝 (F x)) := by
  let u (i : I) := min 1 (max 0 (t i))
  have hu (i : I) : u i ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have heq : u =ᶠ[L] t := hT.mono (fun i hi => by
    dsimp only [u]
    rw [max_eq_right hi.1.le,min_eq_right hi.2])
  have hp0 : 0 < p := by linarith
  let m := ∫ x, (A 0 x)^p ∂μ
  obtain ⟨hm0,hm,C,hC,hgap⟩ := actual_nfresh_gap μ A hA ha hi hd hnot hk hp hpk hki hroot hna
  have hm0' : 0 ≤ m := hm0
  have hm' : m < 1 := hm
  have hC0 : Tendsto (fun n : ℕ => C*m^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hm0' hm').const_mul C
  let X (i : I) (z : Ω × Ω) := stationaryY A (u i) z.2
  refine (ExcursionStationaryTail.stationary_tail (κ := κ) (μ.prod μ) t X
    (fun n i => V A (u i) n) (fun n i => W A (u i) n)
    (profile μ A κ) F (fun n => C*m^n) hp0 hx (hT.mono (fun i hi => hi.1))
    (fun n i => measurable_V A hA ha (hu i) n) (fun n i => measurable_W A hA (u i) n)
    (fun n => mul_nonneg hC (pow_nonneg hm0' n)) hC0
    ?_ ?_ hF ?_ hprof).congr' ?_
  · intro n y
    refine .of_forall fun i => ?_
    have hY : Measurable (stationaryY A (u i)) :=
      ExcursionNonlinearStationary.limit_measurable (hu i) _ (fun j => hA (j+1)) (fun j z => ha (j+1) z)
    have h_law : Measure.map (V A (u i) n) (μ.prod μ) =
        Measure.map (X i) (μ.prod μ) := by
      rw [map_fresh_first μ A hA ha hi hd hnot hk hki hroot (u i) (hu i) n]
      change _ = Measure.map (stationaryY A (u i) ∘ Prod.snd) (μ.prod μ)
      rw [← Measure.map_map hY measurable_snd, measurePreserving_snd.map_eq]
    have he := congrArg (fun ν : Measure ℝ => ν (Ioi y)) h_law
    have hXm : Measurable (X i) := hY.comp measurable_snd
    rw [Measure.map_apply (measurable_V A hA ha (hu i) n) measurableSet_Ioi,
      Measure.map_apply hXm measurableSet_Ioi] at he
    exact he
  · intro n
    filter_upwards [hT,heq] with i hi' hi
    simpa only [hi,m] using (hgap (t i) hi' n).2
  · intro n y hy
    refine (actual_W_tail μ A hA ha hi hd hnot hk hki hroot hna n L t ht
      (hT.mono (fun i hi => hi.1)) y hy).congr' ?_
    filter_upwards [hT,heq] with i hi' hi
    rw [hi,Real.rpow_neg hi'.1.le,div_eq_mul_inv,mul_comm]

  · filter_upwards [heq] with i hi
    have hY : Measurable (stationaryY A (u i)) :=
      ExcursionNonlinearStationary.limit_measurable (hu i) _ (fun j => hA (j+1)) (fun j z => ha (j+1) z)
    have hpre : {z : Ω × Ω | x < X i z} = Prod.snd ⁻¹' {y : Ω | x < stationaryY A (u i) y} := rfl
    have hu' : (μ.prod μ) {z | x < X i z} = μ {z | x < stationaryY A (u i) z} := by
      rw [hpre]
      exact (measurePreserving_snd (μ := μ) (ν := μ)).measure_preimage
        (measurableSet_lt measurable_const hY).nullMeasurableSet
    rw [hu',hi]

/-- Actual stationary nonlinear tail at every positive cutoff, including the zero
profile for infinite tilted mean. -/
theorem actual_stationary_tail {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))) {κ : ℝ} (hk : 0 < κ)
    (hki : Integrable (fun x => (A 0 x)^κ) μ) (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c))
    (L : Filter I) [L.IsCountablyGenerated] (t : I → ℝ)
    (ht : Tendsto t L (𝓝 0)) (hT : ∀ᶠ i in L, t i ∈ Ioc (0:ℝ) 1)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i => (μ {z | x < stationaryY A (t i) z}).toReal / (t i)^κ) L
      (𝓝 (ExcursionActualProfile.kernelLimit (ExcursionTiltedFiniteProfile.tilt μ (A 0) κ)
        (A 0) κ (tailConst μ A κ) x)) := by
  let ν := ExcursionTiltedFiniteProfile.tilt μ (A 0) κ
  have : IsProbabilityMeasure ν := ExcursionTiltedFiniteProfile.tilt_prob μ (A 0) (ha 0) hki hroot
  have htC : 0 ≤ tailConst μ A κ := by
    apply ge_of_tendsto
      (ExcursionRenewalEquation.iid_power_tail_and_uniform_bound A hA ha hi hd hnot hk hki hroot hna).1
    filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    exact mul_nonneg (Real.rpow_nonneg hy _) ENNReal.toReal_nonneg
  apply actual_stationary_tail_of_profile μ A hA ha hi hd hnot hk
    (p := (3/4)*κ) (by linarith) (by linarith) hki hroot hna L t ht hT hx
  · exact ExcursionActualProfile.kernelLimit_cont ν (A 0) (hA 0) (ha 0) hk.le htC hx
  · intro y hy
    exact ExcursionActualProfile.actual_profile_limit μ A hA ha hi hd hk htC hy hki hroot

end ExcursionNF
