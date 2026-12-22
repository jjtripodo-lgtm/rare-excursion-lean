module

public import ExcursionResidualTailLimit
public import ExcursionNFStationaryTail
public import ExcursionProfileMeasurable

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace ExcursionActualResidualProfiles
noncomputable section
open ExcursionResidualDerivative ExcursionResidualTailLimit ExcursionNF
open ExcursionPhysicalCorrector ExcursionManuscriptCoupling ExcursionTaylorBridge
open ExcursionPerpetuityAtRoot

theorem actual_residual_profiles {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (n : ℕ) {κ : ℝ} (hlo : (n:ℝ) < κ) (hhi : κ < (n:ℝ)+1)
    (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hr : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c)) :
    let F := ExcursionActualProfile.kernelLimit (ExcursionTiltedFiniteProfile.tilt μ (A 0) κ)
        (A 0) κ (tailConst μ A κ)
    let J := ∫ x, g μ (A 0) n 0 x * F x
    (∀ d : ℕ,
      Tendsto (fun t => (∫ z, R μ (A 0) n t (W A t d z) ∂(μ.prod μ))/t^κ)
        (𝓝[>] 0) (𝓝 (∫ x, g μ (A 0) n 0 x * profile μ A κ d x))) ∧
    Tendsto (fun d => ∫ x, g μ (A 0) n 0 x * profile μ A κ d x) atTop (𝓝 J) ∧
    Tendsto (fun t => (∫ z, R μ (A 0) n t (stationaryY A t z) ∂μ)/t^κ) (𝓝[>] 0) (𝓝 J) := by
  let F := ExcursionActualProfile.kernelLimit (ExcursionTiltedFiniteProfile.tilt μ (A 0) κ)
        (A 0) κ (tailConst μ A κ)
  have hk : 0 < κ := (Nat.cast_nonneg n).trans_lt hlo
  have hlower (j : Fin n) := ExcursionStrictMoment.subroot (A 0) (hA 0) (ha 0) hnot
    (p := ((j.val+1:ℕ):ℝ)) (by positivity)
    (lt_of_le_of_lt (by exact_mod_cast j.isLt) hlo) hki hr
  have hI (j : Fin n) : Integrable (fun x => (A 0 x)^(j.val+1)) μ := by
    simpa only [Real.rpow_natCast] using (hlower j).1
  have hm (j : Fin n) : moments μ (A 0) j.val ≠ 1 := by
    apply ne_of_lt
    simpa only [moments,Real.rpow_natCast] using (hlower j).2
  obtain ⟨K,hK,hKu⟩ := actual_U_uniform_tail μ A hA ha hi hd hnot hk hki hr hna
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t h₀ h₁
    exact ⟨h₀,h₁.le⟩
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs := hw.mono fun t ht => Real.rpow_pos_of_pos ht.1 (-κ)
  have hY (d : ℕ) : ∀ᶠ t in 𝓝[>] (0:ℝ), Measurable (W A t d) ∧
      ∀ᵐ z ∂(μ.prod μ), 0 ≤ W A t d z := by
    filter_upwards [hw] with t ht
    have he := actual_nfresh_domination μ A hA ha hi hd hnot hk
      (half_pos hk) (half_lt_self hk) hki hr t ⟨ht.1.le,ht.2⟩ d
    exact ⟨measurable_W A hA t d,he.mono fun _ h => h.2.1⟩
  have hCap (d : ℕ) : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x > 0,
      t^(-κ)*((μ.prod μ) {z | x < W A t d z}).toReal ≤ K*x^(-κ) := by
    filter_upwards [hw] with t ht x hx
    have he := actual_nfresh_domination μ A hA ha hi hd hnot hk
      (half_pos hk) (half_lt_self hk) hki hr t ⟨ht.1.le,ht.2⟩ d
    have hsub : ∀ᵐ z ∂(μ.prod μ), z ∈ {z | x < W A t d z} → z ∈ {z | x < U A t d z} :=
      he.mono (fun z h hxz => (show x < W A t d z from hxz).trans_le h.2.2.2)
    have hh := (ENNReal.toReal_mono (measure_ne_top (μ.prod μ) _) (measure_mono_ae hsub)).trans
      (hKu t ht d x hx)
    calc
      _ ≤ t^(-κ)*(K*t^κ/x^κ) := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg ht.1.le _)
      _ = _ := by
        rw [Real.rpow_neg ht.1.le, Real.rpow_neg hx.le]
        field_simp [(Real.rpow_pos_of_pos hx κ).ne',(Real.rpow_pos_of_pos ht.1 κ).ne']
  have hTail (d : ℕ) (x : ℝ) (hx : 0 < x) :
      Tendsto (fun t => t^(-κ)*((μ.prod μ) {z | x < W A t d z}).toReal)
        (𝓝[>] 0) (𝓝 (profile μ A κ d x)) :=
    actual_W_tail μ A hA ha hi hd hnot hk hki hr hna d _ id ht (hw.mono fun _ h => h.1) x hx
  have hTcap (d : ℕ) (x : ℝ) (hx : 0 < x) : |profile μ A κ d x| ≤ K*x^(-κ) := by
    have h := hTail d x hx
    have hn : 0 ≤ profile μ A κ d x := ge_of_tendsto h
      (hw.mono fun t ht => mul_nonneg (Real.rpow_nonneg ht.1.le _) ENNReal.toReal_nonneg)
    rw [abs_of_nonneg hn]
    exact le_of_tendsto h ((hCap d).mono fun t ht => ht x hx)
  refine ⟨fun d => ?_,?_,?_⟩
  · have h := residual_limit_of_positive_tails μ (A 0) (μ.prod μ) (fun t => W A t d)
      (𝓝[>] (0:ℝ)) id (fun t => t^(-κ)) ht hs (hY d) n hlo hhi hI hm hK.le (hCap d)
      (profile μ A κ d) (hTail d)
    apply h.congr'
    filter_upwards [hw] with t ht
    simp [Real.rpow_neg ht.1.le,div_eq_mul_inv,mul_comm]
  · have hC : 0 ≤ tailConst μ A κ := by
      apply ge_of_tendsto
        (ExcursionRenewalEquation.iid_power_tail_and_uniform_bound A hA ha hi hd hnot hk hki hr hna).1
      filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      exact mul_nonneg (Real.rpow_nonneg hx _) ENNReal.toReal_nonneg
    exact profile_limit μ (A 0) n hlo hhi hI hm hK.le (profile μ A κ) F
      (measurable_profile μ A hA κ) hTcap (fun x hx =>
        ExcursionActualProfile.actual_profile_limit μ A hA ha hi hd hk hC hx hki hr)
  · apply actual_stationary_residual_limit μ A hA ha hi hd hnot n hlo hhi hki hr hna F
    intro x hx
    have h := actual_stationary_tail μ A hA ha hi hd hnot hk hki hr hna
      (𝓝[>] (0:ℝ)) id ht hw hx
    apply h.congr'
    filter_upwards [hw] with t ht
    simp [Real.rpow_neg ht.1.le,div_eq_mul_inv,mul_comm]

end
end ExcursionActualResidualProfiles
