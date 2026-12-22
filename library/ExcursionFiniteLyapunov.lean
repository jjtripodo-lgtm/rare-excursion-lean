module

public import ExcursionMellinResidualLimit
public import ExcursionHeadlineNonzero
public import ExcursionActualMellinTransfer
public import ExcursionPhysicalNoninteger

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.Operator

namespace ExcursionFiniteLyapunov
noncomputable section
open ExcursionPhysicalCorrector ExcursionTaylorBridge ExcursionNF
open ExcursionResidualDerivative ExcursionPerpetuityAtRoot RareExcursionComposition

-- Bounds elaboration of the two limit families and their exact identification.
set_option maxHeartbeats 600000 in
theorem actual_noninteger_finite_tilt_of_weighted_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (m : ℕ) {κ : ℝ} (hlo : (m:ℝ) < κ) (hhi : κ < (m:ℝ)+1)
    (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hr : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c))
    (hfin : Integrable (fun x => (A 0 x)^κ * Real.log (A 0 x)) μ)
    (hMellin : Tendsto (fun d : ℕ => ∫ y in Ioi (0:ℝ), (∫ a,
        R μ (A 0) m 0 (iter (fun j => A j a) y d) ∂μ)*y^(-1-κ)) atTop
      (𝓝 ((∫ a, ExcursionIncrement.inc κ (perpetuity A a - 1) ∂μ) *
        (Real.pi / (κ*Real.sin (Real.pi*κ)))))) :
    let P := fun t => ∑ j ∈ Finset.range m, jet (B μ (A 0) m) (j+1)*t^(j+1)
    let Δ := ∫ a, ExcursionIncrement.inc κ (perpetuity A a - 1) ∂μ
    let M := ∫ a, (A 0 a)^κ * Real.log (A 0 a) ∂μ
    (∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ a ∂μ,
      Tendsto (fun d => ExcursionTerminalCorrection.growth (Real.sqrt t) (fun i => A i a) d)
        atTop (𝓝 (ExcursionPhysicalLambda.stationaryRate μ A t))) ∧
    Tendsto (fun t => (ExcursionPhysicalLambda.stationaryRate μ A t - P t)/t^κ)
      (𝓝[>] 0) (𝓝 (Real.pi * (Δ^2 / (κ*M)) / Real.sin (Real.pi*κ))) := by
  let D := ∫ a, ExcursionIncrement.inc κ (perpetuity A a - 1) ∂μ
  let M := ∫ a, (A 0 a)^κ * Real.log (A 0 a) ∂μ
  let J := ∫ x, g μ (A 0) m 0 x *
    ExcursionActualProfile.kernelLimit (ExcursionTiltedFiniteProfile.tilt μ (A 0) κ)
        (A 0) κ (tailConst μ A κ) x
  have hk : 0 < κ := (Nat.cast_nonneg m).trans_lt hlo
  have hres := ExcursionActualResidualProfiles.actual_residual_profiles μ A hA ha hi hd hnot
    m hlo hhi hki hr hna
  have hh : Tendsto (fun d : ℕ => ∫ x, g μ (A 0) m 0 x * profile μ A κ d x) atTop
      (𝓝 ((tailConst μ A κ * κ) * (D * (Real.pi/(κ*Real.sin (Real.pi*κ)))))) := by
    refine (hMellin.const_mul (tailConst μ A κ * κ)).congr' (.of_forall fun d => ?_)
    exact (ExcursionActualMellinTransfer.actual_profile_mellin μ A hA ha hi hd hnot
      m hlo hhi hki hr d).symm
  have hJ : J = Real.pi*(D^2/(κ*M))/Real.sin (Real.pi*κ) := by
    calc
      J = (tailConst μ A κ * κ) * (D*(Real.pi/(κ*Real.sin (Real.pi*κ)))) :=
        tendsto_nhds_unique hres.2.1 hh
      _ = _ := by
        have ht : tailConst μ A κ = D/(κ*M) := by simp only [tailConst,ite_eq_left hfin,D,M]
        rw [ht]
        have hM : 0 < M := (ExcursionHeadlineConstants.actual_tilted_mean μ A (hA 0) (ha 0)
          hnot hk hki hr).1 hfin
        have hs := ExcursionHeadlineConstants.sin_noninteger hlo hhi
        field_simp [hk.ne', hM.ne', hs]
  exact ExcursionPhysicalNoninteger.stationary_to_actual_lyapunov μ A hA ha hi hd hnot m
    hk hlo hhi hki hr _ (hJ ▸ hres.2.2)


-- Explicit original-model composition turns the ratio formulation into the
-- paper's iterated maps without changing the integration measure.
set_option maxHeartbeats 700000 in
theorem actual_noninteger_finite_tilt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (m : ℕ) {κ : ℝ} (hlo : (m:ℝ) < κ) (hhi : κ < (m:ℝ)+1)
    (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hr : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c))
    (hfin : Integrable (fun x => (A 0 x)^κ * Real.log (A 0 x)) μ) :
    let P := fun t => ∑ j ∈ Finset.range m, jet (B μ (A 0) m) (j+1)*t^(j+1)
    let Δ := ∫ a, ExcursionIncrement.inc κ (perpetuity A a - 1) ∂μ
    let M := ∫ a, (A 0 a)^κ * Real.log (A 0 a) ∂μ
    (∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ a ∂μ,
      Tendsto (fun d => ExcursionTerminalCorrection.growth (Real.sqrt t) (fun i => A i a) d)
        atTop (𝓝 (ExcursionPhysicalLambda.stationaryRate μ A t))) ∧
    Tendsto (fun t => (ExcursionPhysicalLambda.stationaryRate μ A t - P t)/t^κ)
      (𝓝[>] 0) (𝓝 (Real.pi * (Δ^2 / (κ*M)) / Real.sin (Real.pi*κ))) := by
  apply actual_noninteger_finite_tilt_of_weighted_limit μ A hA ha hi hd hnot m hlo hhi hki hr hna hfin
  have hQ (d : ℕ) (a : Ω) :
      RareExcursionComposition.prod (fun j => A j a) d = ExcursionActualRatioFactor.Q A d a := by
    induction d with
    | zero => simp [RareExcursionComposition.prod,ExcursionActualRatioFactor.Q]
    | succ d ih =>
      rw [RareExcursionComposition.prod,ih]
      unfold ExcursionActualRatioFactor.Q
      rw [Finset.prod_range_succ,mul_comm]
  have hS (d : ℕ) (a : Ω) :
      RareExcursionComposition.sum (fun j => A j a) d = partialSum A d a := by
    induction d with
    | zero => simp [RareExcursionComposition.sum,partialSum]
    | succ d ih =>
      rw [RareExcursionComposition.sum,ih,hQ]
      unfold ExcursionActualRatioFactor.Q partialSum
      rw [Finset.sum_range_succ]
  refine (ExcursionMellinResidualLimit.depth_limit μ A hA ha hi hd hnot m hlo hhi hki hr).congr'
    (.of_forall fun d => ?_)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun a => by
    change R μ (A 0) m 0 (ExcursionActualRatioFactor.Q A d a*y/(1+partialSum A d a*y))*y^(-1-κ) =
      R μ (A 0) m 0 (iter (fun j => A j a) y d)*y^(-1-κ)
    rw [iter_formula _ (fun j => ha j a) (show 0 ≤ y from (show 0 < y from hy).le),hQ,hS]

end
end ExcursionFiniteLyapunov
