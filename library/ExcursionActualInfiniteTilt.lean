module

public import ExcursionInfiniteTilt
public import ExcursionUniformRemainder
public import ExcursionManuscriptCoupling

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace ExcursionActualInfiniteTilt
noncomputable section
open ExcursionNonlinearStationary ExcursionManuscriptCoupling ExcursionPhysicalCorrector
open ExcursionPerpetuityAtRoot ExcursionTaylorBridge

/-- The affine perpetuity paired with the real pullback stationary variable has
the zero critical tail of the original process in the infinite-tilt case. -/
theorem tailX_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))) {κ : ℝ}
    (hk : 0 < κ) (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hr : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c))
    (hInf : ¬ Integrable (fun x => (A 0 x)^κ * Real.log (A 0 x)) μ) :
    Tendsto (fun y => y^κ * (μ {x | y < tailX A x}).toReal) atTop (𝓝 0) := by
  let B : ℕ → Ω → ℝ := fun i => A (i+1)
  have hmA : Measurable (perpetuity A) :=
    ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval hA)
  have hmB : Measurable (perpetuity B) :=
    ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval (fun i => hA (i+1)))
  have hmap := ExcursionAffine.shift_law A hA ha hi hd hnot hk hki hr
  have h := (ExcursionRenewalEquation.iid_power_tail_and_uniform_bound
    A hA ha hi hd hnot hk hki hr hna).1
  dsimp only at h
  rw [ite_eq_right hInf] at h
  apply h.congr
  intro y
  have he := congrArg (fun ν : Measure ℝ => ν (Ioi (y+1))) hmap
  rw [Measure.map_apply hmA measurableSet_Ioi, Measure.map_apply hmB measurableSet_Ioi] at he
  have hAset : perpetuity A ⁻¹' Ioi (y+1) = {x | y < perpetuity A x - 1} := by
    ext x
    change y+1 < perpetuity A x ↔ y < perpetuity A x-1
    exact lt_sub_iff_add_lt.symm
  have hBset : perpetuity B ⁻¹' Ioi (y+1) = {x | y < tailX A x} := by
    ext x
    change y+1 < perpetuity B x ↔ y < perpetuity B x-1
    exact lt_sub_iff_add_lt.symm
  rw [hAset,hBset] at he
  rw [he]

/-- For a noninteger positive root with infinite tilted logarithmic mean, the
normalized expectation of the actual stationary residual vanishes. -/
theorem actual_infinite_residual_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (n : ℕ) {κ : ℝ} (hlo : (n:ℝ) < κ) (hhi : κ < (n:ℝ)+1)
    (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hr : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c))
    (hInf : ¬ Integrable (fun x => (A 0 x)^κ * Real.log (A 0 x)) μ) :
    Tendsto (fun t =>
      (∫ x, R μ (A 0) n t (stationaryY A t x) ∂μ)/t^κ) (𝓝[>] 0) (𝓝 0) := by
  let p : ℝ := ((n:ℝ)+κ)/2
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hk : 0 < κ := hn.trans_lt hlo
  have hp : 0 < p := by dsimp [p]; linarith
  have hpk : p < κ := by dsimp [p]; linarith
  have hnp : (n:ℝ) ≤ p := by dsimp [p]; linarith
  obtain ⟨mX,_,hInputs⟩ := actual_scalar_inputs μ A hA ha hi hd hnot hk hp hpk hki hr
  have ht0 := tailX_zero μ A hA ha hi hd hnot hk hki hr hna hInf
  have hlower (j : Fin n) := ExcursionStrictMoment.subroot (A 0) (hA 0) (ha 0) hnot
    (p := ((j.val+1:ℕ):ℝ)) (by positivity)
    (lt_of_le_of_lt (by exact_mod_cast j.isLt) hlo) hki hr
  have hI (j : Fin n) : Integrable (fun x => (A 0 x)^(j.val+1)) μ := by
    simpa only [Real.rpow_natCast] using (hlower j).1
  have hm (j : Fin n) : moments μ (A 0) j.val ≠ 1 := by
    apply ne_of_lt
    simpa only [moments,Real.rpow_natCast] using (hlower j).2
  have mR (t : ℝ) : Measurable (R μ (A 0) n t) := by
    rw [funext (ExcursionUniformRemainder.original_rational_form μ (A 0) n hI t)]
    apply Measurable.sub
    · apply Measurable.add (Real.measurable_log.comp (measurable_const.add measurable_id))
      refine Finset.measurable_sum (M := ℝ) (Finset.univ : Finset (Fin n)) (fun j _ => ?_)
      fun_prop
    · exact measurable_const
  obtain ⟨C₁,hC₁,hnear⟩ := ExcursionUniformRemainder.actual_near_tail_bound μ (A 0) n hI hm
  obtain ⟨C₂,hC₂,hfar⟩ := ExcursionUniformRemainder.actual_far_tail_bound μ (A 0) n hI hm
  let C := C₁+C₂*(2+(2:ℝ)^p/p)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC₁' : C₁ ≤ C := le_add_of_nonneg_right (by positivity)
  have hC₂' : C₂*(2+(2:ℝ)^p/p) ≤ C := le_add_of_nonneg_left hC₁
  refine ExcursionInfiniteTilt.normalized_zero μ (tailX A) mX (stationaryY A)
    (fun t x => R μ (A 0) n t (stationaryY A t x))
    hp hpk hhi hC ht0 ?_
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Icc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t h₀ h₁
    exact ⟨h₀.le,h₁.le⟩
  filter_upwards [hw,hnear.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0),
    hfar.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with t ht htnear htfar
  have mY : Measurable (stationaryY A t) :=
    limit_measurable ht (fun i => A (i+1)) (fun i => hA (i+1)) (fun i => ha (i+1))
  refine ⟨(mR t).comp mY, ?_⟩
  filter_upwards [(hInputs t ht).1] with x hx
  let y := stationaryY A t x
  have hy : 0 ≤ y := limit_nonneg ht (fun i => A (i+1) x) (fun i => ha (i+1) x)
  refine ⟨hy, hx, ?_⟩
  change |R μ (A 0) n t y| ≤ C * ExcursionInfiniteTilt.envelope ((n:ℝ)+1) p y
  by_cases hb : 1 < y
  · rw [ExcursionInfiniteTilt.envelope,min_eq_right hb.le,Real.one_rpow,ite_eq_left hb]
    have hpow : 1 ≤ y^p := Real.one_le_rpow hb.le hp.le
    have hny : y^n ≤ y^p := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hb.le hnp
    have hlog : Real.log (1+y) ≤ ((2:ℝ)^p/p)*y^p := by
      refine (Real.log_le_rpow_div (by linarith) hp).trans ?_
      refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith)
        (show 1+y ≤ 2*y by linarith) hp.le) hp.le).trans_eq ?_
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hy]; ring
    calc
      _ ≤ C₂*(1+y^n+Real.log (1+y)) := htfar y hb.le
      _ ≤ C₂*((2+(2:ℝ)^p/p)*y^p) := by
        apply mul_le_mul_of_nonneg_left _ hC₂
        rw [add_mul,two_mul]
        linarith
      _ = (C₂*(2+(2:ℝ)^p/p))*y^p := (mul_assoc _ _ _).symm
      _ ≤ C*y^p := mul_le_mul_of_nonneg_right hC₂' (Real.rpow_nonneg hy _)
      _ ≤ C*(1+y^p) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC
  · rw [ExcursionInfiniteTilt.envelope,min_eq_left (le_of_not_gt hb),ite_eq_right hb,
      Real.zero_rpow hp.ne',add_zero, ← Nat.cast_succ,Real.rpow_natCast]
    exact (htnear y ⟨hy,le_of_not_gt hb⟩).trans (mul_le_mul_of_nonneg_right hC₁' (pow_nonneg hy _))

end
end ExcursionActualInfiniteTilt
