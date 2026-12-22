module

public import ExcursionResidualDerivative
public import ExcursionWeightedTailTest
public import ExcursionManuscriptCoupling

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace ExcursionResidualTailLimit
noncomputable section
open ExcursionResidualDerivative ExcursionNonlinearStationary ExcursionManuscriptCoupling
open ExcursionPhysicalCorrector ExcursionTaylorBridge

/-- Weighted domination and the exact signed layer-cake pass convert any
nonnegative family's positive-threshold tails into the true residual limit. -/
theorem residual_limit_of_positive_tails {Ω I Γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Γ] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ)
    (ν : Measure Γ) [IsProbabilityMeasure ν] (Y : I → Γ → ℝ)
    (L : Filter I) [L.IsCountablyGenerated] (t s : I → ℝ)
    (ht : Tendsto t L (𝓝 0)) (hs : ∀ᶠ i in L, 0 < s i)
    (hY : ∀ᶠ i in L, Measurable (Y i) ∧ ∀ᵐ z ∂ν, 0 ≤ Y i z)
    (n : ℕ) {κ K : ℝ} (hlo : (n:ℝ) < κ) (hhi : κ < (n:ℝ)+1)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) (hK : 0 ≤ K)
    (hCap : ∀ᶠ i in L, ∀ x > 0, s i*(ν {z | x < Y i z}).toReal ≤ K*x^(-κ))
    (T : ℝ → ℝ)
    (hTail : ∀ x > 0, Tendsto (fun i => s i*(ν {z | x < Y i z}).toReal) L (𝓝 (T x))) :
    Tendsto (fun i => s i*∫ z, R μ A n (t i) (Y i z) ∂ν) L
      (𝓝 (∫ x, g μ A n 0 x*T x)) := by
  obtain ⟨C,_,hD⟩ := eventual_dom μ A n hA hm κ
  let D := dom n κ C
  have hDI : Integrable D := integrable_dom n hlo hhi C
  have hG : ∀ᶠ i in L, Measurable (g μ A n (t i)) := .of_forall fun i => measurable_g μ A n (t i)
  have hD' := ht.eventually hD
  have hB : ∀ᶠ i in L, ∀ x : ℝ,
      |g μ A n (t i) x*(s i*(ν {z | x < Y i z}).toReal)| ≤ K*D x := by
    filter_upwards [hs,hD',hCap] with i hsi hdi hci
    intro x
    by_cases hx : 0 < x
    · rw [abs_mul,abs_of_nonneg (mul_nonneg hsi.le ENNReal.toReal_nonneg)]
      calc
        _ ≤ |g μ A n (t i) x| *(K*x^(-κ)) :=
          mul_le_mul_of_nonneg_left (hci x hx) (abs_nonneg _)
        _ = K*(|g μ A n (t i) x| *x^(-κ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hdi x) hK
    · have hx₁ : x ∉ Ioc (0:ℝ) 1 := fun h => hx h.1
      have hx₂ : x ∉ Ioi (1:ℝ) := fun h => hx (zero_lt_one.trans h)
      simp [g,indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx),D,dom,
        indicator_of_notMem hx₁,indicator_of_notMem hx₂]
  have hI : ∀ᶠ i in L, Integrable (fun x => |g μ A n (t i) x| *(ν {z | x < Y i z}).toReal) := by
    filter_upwards [hs,hY,hG,hB] with i hsi hYi hGi hBi
    have hP : Measurable (fun x => (ν {z | x < Y i z}).toReal) :=
      (measurable_measure_prodMk_left (ν := ν) (s := {p : ℝ × Γ | p.1 < Y i p.2})
        (measurableSet_lt measurable_fst (hYi.1.comp measurable_snd))).ennreal_toReal
    refine ((hDI.const_mul K).div_const (s i)).mono' (((continuous_abs.measurable.comp hGi).mul hP).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)]
    apply (le_div_iff₀ hsi).2
    have h := hBi x
    rw [abs_mul,abs_of_nonneg (mul_nonneg hsi.le ENNReal.toReal_nonneg)] at h
    convert h using 1
    ring
  have hlim : ∀ᵐ x ∂volume,
      Tendsto (fun i => g μ A n (t i) x*(s i*(ν {z | x < Y i z}).toReal)) L
        (𝓝 (g μ A n 0 x*T x)) := by
    apply ae_of_all
    intro x
    by_cases hx : 0 < x
    · exact ((continuousAt_g μ A n hm x).tendsto.comp ht).mul (hTail x hx)
    · simp only [g,indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx),zero_mul]
      exact tendsto_const_nhds
  have hab := ExcursionWeightedTailTest.weighted_tail_limit ν Y L
    (hY.mono fun _ h => h.1) s (fun i => g μ A n (t i)) hG hI
    (g μ A n 0) T (fun x => K*D x) (hDI.const_mul K)
    (hB.mono fun _ h => ae_of_all _ h) hlim
  refine hab.congr' ?_
  have h0 := ht.eventually (physical_cancellation μ A n hA hm)
  filter_upwards [hY,h0] with i hi hi0
  apply congrArg (fun z : ℝ => s i*z)
  apply integral_congr_ae
  filter_upwards [hi.2] with z hz
  rw [integral_g_eq_residual_sub μ A n hA hm (t i) _ hz,hi0.1,sub_zero]

theorem actual_stationary_residual_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (n : ℕ) {κ : ℝ} (hlo : (n:ℝ) < κ) (hhi : κ < (n:ℝ)+1)
    (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hr : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c))
    (T : ℝ → ℝ)
    (hTail : ∀ x > 0, Tendsto (fun t => t^(-κ)*(μ {z | x < stationaryY A t z}).toReal)
      (𝓝[>] 0) (𝓝 (T x))) :
    Tendsto (fun t => (∫ z, R μ (A 0) n t (stationaryY A t z) ∂μ)/t^κ)
      (𝓝[>] 0) (𝓝 (∫ x, g μ (A 0) n 0 x*T x)) := by
  have hk : 0 < κ := (Nat.cast_nonneg n).trans_lt hlo
  have hlower (j : Fin n) := ExcursionStrictMoment.subroot (A 0) (hA 0) (ha 0) hnot
    (p := ((j.val+1:ℕ):ℝ)) (by positivity)
    (lt_of_le_of_lt (by exact_mod_cast j.isLt) hlo) hki hr
  have hI (j : Fin n) : Integrable (fun x => (A 0 x)^(j.val+1)) μ := by
    simpa only [Real.rpow_natCast] using (hlower j).1
  have hm (j : Fin n) : moments μ (A 0) j.val ≠ 1 := by
    apply ne_of_lt
    simpa only [moments,Real.rpow_natCast] using (hlower j).2
  obtain ⟨_,_,hInputs⟩ := actual_scalar_inputs μ A hA ha hi hd hnot hk
    (half_pos hk) (half_lt_self hk) hki hr
  obtain ⟨K,hK,hKbound⟩ := actual_tail_uniform μ A hA ha hi hd hnot hk hki hr hna
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t h₀ h₁
    exact ⟨h₀,h₁.le⟩
  have hY : ∀ᶠ t in 𝓝[>] (0:ℝ), Measurable (stationaryY A t) ∧
      ∀ᵐ z ∂μ, 0 ≤ stationaryY A t z := by
    filter_upwards [hw] with t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    exact ⟨limit_measurable ht' (fun i => A (i+1)) (fun i => hA (i+1)) (fun i => ha (i+1)),
      ae_of_all _ fun z => limit_nonneg ht' _ (fun i => ha (i+1) z)⟩
  have hCap : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x > 0,
      t^(-κ)*(μ {z | x < stationaryY A t z}).toReal ≤ K*x^(-κ) := by
    filter_upwards [hw] with t ht x hx
    have hsub : ∀ᵐ z ∂μ, z ∈ {z | x < stationaryY A t z} → z ∈ {z | x/t < tailX A z} := by
      filter_upwards [(hInputs t ⟨ht.1.le,ht.2⟩).1] with z hz hzx
      exact (div_lt_iff₀ ht.1).2 (by simpa [mul_comm] using (show x < stationaryY A t z from hzx).trans_le hz)
    have hh := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans
      (hKbound (x/t) (div_pos hx ht.1))
    calc
      _ ≤ t^(-κ)*(K/(x/t)^κ) := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg ht.1.le _)
      _ = _ := by
        rw [Real.div_rpow hx.le ht.1.le,Real.rpow_neg ht.1.le,Real.rpow_neg hx.le]
        field_simp [(Real.rpow_pos_of_pos hx κ).ne',(Real.rpow_pos_of_pos ht.1 κ).ne']
  have hab := residual_limit_of_positive_tails μ (A 0) μ (stationaryY A) (𝓝[>] (0:ℝ))
    id (fun t => t^(-κ)) (tendsto_id.mono_left nhdsWithin_le_nhds)
    (hw.mono fun t ht => Real.rpow_pos_of_pos ht.1 _) hY n hlo hhi hI hm hK.le hCap T hTail
  apply hab.congr'
  filter_upwards [hw] with t ht
  simp [Real.rpow_neg ht.1.le,div_eq_mul_inv,mul_comm]

end
end ExcursionResidualTailLimit

namespace ExcursionResidualTailLimit
open ExcursionResidualDerivative ExcursionTaylorBridge
noncomputable section

/-- Dominated limit of fixed-depth signed residual profiles. Forms are needed
only on positive thresholds, since the signed derivative vanishes otherwise. -/
theorem profile_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) {κ K : ℝ} (hlo : (n:ℝ) < κ) (hhi : κ < (n:ℝ)+1)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) (hK : 0 ≤ K)
    (Tn : ℕ → ℝ → ℝ) (T : ℝ → ℝ) (mTn : ∀ d, Measurable (Tn d))
    (hCap : ∀ d x, 0 < x → |Tn d x| ≤ K*x^(-κ))
    (hLim : ∀ x > 0, Tendsto (fun d => Tn d x) atTop (𝓝 (T x))) :
    Tendsto (fun d => ∫ x, g μ A n 0 x*Tn d x) atTop (𝓝 (∫ x, g μ A n 0 x*T x)) := by
  obtain ⟨C,_,hD⟩ := eventual_dom μ A n hA hm κ
  let D := dom n κ C
  have hDI : Integrable D := integrable_dom n hlo hhi C
  have hD0 := hD.self_of_nhds
  apply tendsto_integral_filter_of_dominated_convergence (fun x => K*D x)
  · exact .of_forall fun d => ((measurable_g μ A n 0).mul (mTn d)).aestronglyMeasurable
  · refine .of_forall fun d => ae_of_all _ fun x => ?_
    by_cases hx : 0 < x
    · rw [Real.norm_eq_abs,abs_mul]
      calc
        _ ≤ |g μ A n 0 x| *(K*x^(-κ)) := mul_le_mul_of_nonneg_left (hCap d x hx) (abs_nonneg _)
        _ = K*(|g μ A n 0 x| * x^(-κ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hD0 x) hK
    · have hx₁ : x ∉ Ioc (0:ℝ) 1 := fun h => hx h.1
      have hx₂ : x ∉ Ioi (1:ℝ) := fun h => hx (zero_lt_one.trans h)
      simp [g,indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx),D,dom,
        indicator_of_notMem hx₁,indicator_of_notMem hx₂]
  · exact hDI.const_mul K
  · apply ae_of_all
    intro x
    by_cases hx : 0 < x
    · exact tendsto_const_nhds.mul (hLim x hx)
    · simp only [g,indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx),zero_mul]
      exact tendsto_const_nhds

end
end ExcursionResidualTailLimit
