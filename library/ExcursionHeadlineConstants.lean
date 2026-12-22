module

public import ExcursionGoldieOriginalLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace ExcursionHeadlineConstants
open ExcursionPerpetuityAtRoot ExcursionRenewalEquation

theorem delta_positive {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A ρ) (hd : ∀ n, Measure.map (A n) ρ = Measure.map (A 0) ρ)
    (hnot : ¬ (A 0 =ᵐ[ρ] fun _ => (1 : ℝ)))
    {κ : ℝ} (hk : 0 < κ) (hkI : Integrable (fun x => (A 0 x)^κ) ρ)
    (hr : (∫ x, (A 0 x)^κ ∂ρ) = 1) :
    let d := fun x => ExcursionIncrement.inc κ (perpetuity A x-1)
    Integrable d ρ ∧ 0 < ∫ x, d x ∂ρ := by
  let d := fun x => ExcursionIncrement.inc κ (perpetuity A x-1)
  have mH : Measurable (perpetuity A) := ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval hA)
  have mD : Measurable d := by
    unfold d ExcursionIncrement.inc
    exact ((measurable_const.add (mH.sub measurable_const)).pow_const κ).sub
      ((mH.sub measurable_const).pow_const κ)
  have hX : ∀ᵐ x ∂ρ, 0 ≤ perpetuity A x-1 := by
    filter_upwards [ExcursionAffine.ae_affine_identity A hA ha hi hd hnot hk hkI hr] with x hx
    rw [hx,add_comm (1:ℝ),add_sub_cancel_right]
    exact mul_nonneg (ha 0 x) (tsum_nonneg fun _ => Finset.prod_nonneg fun j _ => ha (j+1) x)
  have hDp : ∀ᵐ x ∂ρ, 0 < d x := by
    filter_upwards [hX] with x hx
    apply sub_pos.mpr
    exact Real.rpow_lt_rpow hx (by linarith) hk
  have hI : Integrable d ρ := by
    rcases le_or_gt κ 1 with h1 | h1
    · apply (integrable_const (1:ℝ)).mono' mD.aestronglyMeasurable
      filter_upwards [hX] with x hx
      have hh := ExcursionIncrement.bounded_subcritical hk.le h1 hx
      rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
      exact hh.2
    · have hP := perpetuity_integrable_rpow A hA ha hi hd hnot
        (p := κ-1) (sub_pos.mpr h1) (by linarith) hkI hr
      apply (hP.const_mul κ).mono' mD.aestronglyMeasurable
      filter_upwards [hX] with x hx
      have hh := ExcursionIncrement.bounded_supercritical h1.le hx
      change ‖ExcursionIncrement.inc κ (perpetuity A x - 1)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg hh.1]
      convert hh.2 using 2
      congr 1
      ring
  refine ⟨hI,?_⟩
  have hDn : 0 ≤ᵐ[ρ] d := hDp.mono (fun _ h => h.le)
  have hn := integral_nonneg_of_ae hDn
  by_contra! hle
  have hp := (integral_eq_zero_iff_of_nonneg_ae hDn hI).1 (le_antisymm hle hn)
  have hFalse : ∀ᵐ _x ∂ρ, False := by
    filter_upwards [hp,hDp] with x h0 hpos
    exact (ne_of_gt hpos) h0
  have hz : ρ = 0 := by simpa using hFalse
  have h := congrArg (fun ν : Measure Ω => ν univ) hz
  simp at h

theorem actual_tilted_mean {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (A : ℕ → Ω → ℝ)
    (hA : Measurable (A 0)) (ha : ∀ x, 0 ≤ A 0 x)
    (hnot : ¬ (A 0 =ᵐ[ρ] fun _ => (1 : ℝ)))
    {κ : ℝ} (hk : 0 < κ) (hkI : Integrable (fun x => (A 0 x)^κ) ρ)
    (hr : (∫ x, (A 0 x)^κ ∂ρ) = 1) :
    let L := fun x => (A 0 x)^κ * Real.log (A 0 x)
    let F := tiltedLog (actualMultiplier ρ A) κ
    (Integrable L ρ → 0 < ∫ x, L x ∂ρ) ∧
      (¬ Integrable L ρ → (∫⁻ w, ENNReal.ofReal w ∂F) = ⊤) ∧
      Integrable (fun w => max (-w) 0) F := by
  let F := tiltedLog (actualMultiplier ρ A) κ
  let p := κ/2
  have hp : 0 < p := half_pos hk
  have hpk : p < κ := half_lt_self hk
  have hθ : 0 < κ-p := sub_pos.mpr hpk
  have hsub := ExcursionStrictMoment.subroot (A 0) hA ha hnot hp hpk hkI hr
  have hkL : (∫⁻ a, density κ a ∂actualMultiplier ρ A) = 1 := by
    rw [actual_mass_moment A hA ha hkI, hr, ENNReal.ofReal_one]
  have hpL : (∫⁻ a, density p a ∂actualMultiplier ρ A) < 1 := by
    rw [actual_mass_moment A hA ha hsub.1, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hsub.2
  let : IsProbabilityMeasure F := tiltedLog_prob _ hkL
  have hsmall : (∫⁻ x, ENNReal.ofReal (Real.exp (-(κ-p)*x)) ∂F) < 1 := by
    change (∫⁻ x, ENNReal.ofReal (Real.exp (-(κ-p)*x)) ∂tiltedLog (actualMultiplier ρ A) κ) < 1
    rw [tiltedLog_lintegral _ hp hpk]
    exact hpL
  have hEi : Integrable (fun x => Real.exp (-(κ-p)*x)) F := by
    refine ⟨(Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (Real.exp_pos _).le)]
    exact hsmall.trans ENNReal.one_lt_top
  have hEr : ∫ x, Real.exp (-(κ-p)*x) ∂F < 1 := by
    have h := (ENNReal.toReal_lt_toReal (ne_of_lt (hsmall.trans ENNReal.one_lt_top))
      ENNReal.one_ne_top).mpr hsmall
    rw [← ofReal_integral_eq_lintegral_ofReal hEi (.of_forall fun _ => (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le), ENNReal.toReal_one] at h
    exact h
  obtain ⟨heq,hI⟩ := tilted_log_mean_original ρ A hA ha κ
  refine ⟨?_ ,?_ ,ExcursionDriftSign.negative_integrable F hθ hEi⟩
  · intro h
    rw [← heq]
    exact ExcursionDriftSign.mean_positive F hθ (hI.mpr h) hEi hEr
  · intro h
    exact ExcursionDriftSign.positive_infinite_of_nonintegrable F hθ hEi (h ∘ hI.mp)

end ExcursionHeadlineConstants
