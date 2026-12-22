module

public import RareCutoffLevyMeasure
public import RareHeavyFixedBlock

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace RareCutoffCompound
open RareBlockCharacteristic
variable {J : Type*} [Fintype J]

theorem weighted_compensated_test_integrable (u h : J → ℝ) {κ H : ℝ}
    (hk1 : 1 < κ) (hk2 : κ < 2) (hH : 0 ≤ H)
    (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H) :
    IntegrableOn (fun x => x^(-1-κ) • test u h x) (Ioi 0) := by
  obtain ⟨M,hM,hRange⟩ := valid_halfline u h hH hh
  have ha : -1/(2*(1+H)) ≤ (0:ℝ) := by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have hD (x : ℝ) (hx : 0 ≤ x) := hRange x (ha.trans hx)
  have mg' : Measurable (test₁ u h) := by
    have mp : Measurable (phase u h) := by
      unfold phase
      exact Finset.measurable_sum _ fun j _ => (Real.measurable_log.comp
        ((measurable_const.mul measurable_id).const_add 1)).const_mul (u j)
    have mp₁ : Measurable (phase₁ u h) := by
      unfold phase₁
      exact Finset.measurable_sum _ fun j _ => measurable_const.div
        ((measurable_const.mul measurable_id).const_add 1)
    have mo : Measurable (osc u h) := by
      unfold osc
      fun_prop
    unfold test₁
    fun_prop
  have h0 := gaussian_coefficient u h
  have hgd (x : ℝ) (hx : 0 ≤ x) := (hD x hx).2.1
  have hg (x : ℝ) (hx : 0 ≤ x) := (hD x hx).1
  refine (RareVectorMellin.primitive_mellin (test u h) (test₁ u h) mg' (by linarith)
    (RareHeavyDerivativeEnvelope.weighted mg' h0.2.1 hM hk1 hk2 hgd
      (fun x hx => (hD x hx).2.2.2.1) (fun x hx => (hD x hx).2.2.2.2.1)) ?_).1
  intro y hy
  have hsub : uIcc (0:ℝ) y ⊆ Ici 0 := by
    rw [uIcc_of_le hy.le]
    exact fun _ hx => hx.1
  have hd : ContinuousOn (test₁ u h) (Ici 0) :=
    fun x hx => (hgd x hx).continuousAt.continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hg x (hsub hx)) ((hd.mono hsub).intervalIntegrable (μ := volume))
  rwa [h0.1, sub_zero, intervalIntegral.integral_of_le hy.le,
    integral_Ioc_eq_integral_Ioo, eq_comm] at he

theorem compensated_test_integrable_intensity (u h : J → ℝ) {κ H R : ℝ}
    (hk1 : 1 < κ) (hk2 : κ < 2) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H) :
    Integrable (test u h) (RarePoissonIntensity.intensity κ R) := by
  unfold RarePoissonIntensity.intensity
  let w : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (R*x^(-1-κ))
  have mw : Measurable w := ((measurable_id.pow_const _).const_mul R).ennreal_ofReal
  change Integrable _ ((volume.restrict (Ioi (0:ℝ))).withDensity w)
  rw [integrable_withDensity_iff_integrable_smul' mw
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine ((weighted_compensated_test_integrable u h hk1 hk2 hH hh).smul R).congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  dsimp only [w, Pi.smul_apply]
  rw [ENNReal.toReal_ofReal (mul_nonneg hR (Real.rpow_nonneg (le_of_lt hx) _)),smul_smul]

theorem cutoff_compensated_exponent (u h : J → ℝ) {κ H R : ℝ}
    (hk1 : 1 < κ) (hk2 : κ < 2) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H) :
    Tendsto (fun δ : ℝ => ∫ x, test u h x ∂levyCut κ R δ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, test u h x ∂RarePoissonIntensity.intensity κ R)) := by
  let μ := RarePoissonIntensity.intensity κ R
  have hi := compensated_test_integrable_intensity u h hk1 hk2 hH hR hh
  have hpos : ∀ᵐ x ∂μ, 0 < x := by
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (μ := volume) measurableSet_Ioi)
  simp only [levyCut, ← integral_indicator measurableSet_Ioi]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖test u h x‖)
    (Eventually.of_forall fun δ => hi.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun δ => ae_of_all _ fun x => ?_) hi.norm ?_
  · by_cases hx : x ∈ Ioi δ
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  · filter_upwards [hpos] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_lt_nhds hx).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with δ hδ
    exact (indicator_of_mem hδ _).symm

theorem intensity_compensated_exponent_eq (u h : J → ℝ) {κ R : ℝ}
    (hR : 0 ≤ R) :
    (∫ x, test u h x ∂RarePoissonIntensity.intensity κ R) =
      R • (∫ x in Ioi (0:ℝ), x^(-1-κ) • test u h x) := by
  unfold RarePoissonIntensity.intensity
  let w : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (R*x^(-1-κ))
  have mw : Measurable w := ((measurable_id.pow_const _).const_mul R).ennreal_ofReal
  change (∫ x, test u h x ∂((volume.restrict (Ioi (0:ℝ))).withDensity w)) = _
  rw [integral_withDensity_eq_integral_toReal_smul mw
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  dsimp only [w]
  rw [ENNReal.toReal_ofReal (mul_nonneg hR (Real.rpow_nonneg (le_of_lt hx) _)),smul_smul]

theorem cutoff_characteristic_to_mellin (u h : J → ℝ) {κ H R : ℝ}
    (hk1 : 1 < κ) (hk2 : κ < 2) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H) :
    Tendsto (fun δ : ℝ => Complex.exp (∫ x, test u h x ∂levyCut κ R δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.exp (R • (∫ x in Ioi (0:ℝ), x^(-1-κ) • test u h x)))) := by
  rw [← intensity_compensated_exponent_eq u h hR]
  exact (Complex.continuous_exp.tendsto _).comp
    (cutoff_compensated_exponent u h hk1 hk2 hH hR hh)

end RareCutoffCompound
end
