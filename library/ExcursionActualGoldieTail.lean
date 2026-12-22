module

public import ExcursionActualForcingMass
public import ExcursionConvolutionJoin
public import ExcursionWindowCap
public import ExcursionConvolutionOccupation

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
namespace ExcursionRenewalEquation
open ExcursionHarmonicEnergy ExcursionPerpetuityAtRoot ExcursionConvolutionOccupation

noncomputable section
def actualPotential {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (A : ℕ → Ω → ℝ) (κ : ℝ) : Measure ℝ :=
  Measure.sum (convolutionPowers (tiltedLog (actualMultiplier ρ A) κ))

theorem actual_mass_moment {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    (A : ℕ → Ω → ℝ) (hA : Measurable (A 0)) (hn : ∀ x, 0 ≤ A 0 x)
    {r : ℝ} (hi : Integrable (fun x => (A 0 x)^r) ρ) :
    (∫⁻ a, density r a ∂actualMultiplier ρ A) = ENNReal.ofReal (∫ x, (A 0 x)^r ∂ρ) := by
  have hmap : Measurable (fun x => Real.toNNReal (A 0 x)) := measurable_real_toNNReal.comp hA
  unfold actualMultiplier
  rw [lintegral_map (density_meas r) hmap, ofReal_integral_eq_lintegral_ofReal hi]
  · apply lintegral_congr
    intro x
    exact congrArg (fun y : ℝ => ENNReal.ofReal (y^r)) (Real.coe_toNNReal _ (hn x))
  · exact ae_of_all _ (fun x => Real.rpow_nonneg (hn x) _)

theorem actual_iid_tail_from_windows {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A ρ) (hd : ∀ n, Measure.map (A n) ρ = Measure.map (A 0) ρ)
    (hnot : ¬ (A 0 =ᵐ[ρ] fun _ => (1 : ℝ)))
    {κ : ℝ} (hk : 0 < κ) (hkI : Integrable (fun x => (A 0 x)^κ) ρ)
    (hroot : (∫ x, (A 0 x)^κ ∂ρ) = 1) (c : ℝ)
    (htrans : ∀ b > 0, Tendsto (fun z =>
      ((actualPotential ρ A κ) (Ioc z (z+b))).toReal) atTop (𝓝 (b*c))) :
    Tendsto (fun z => Real.exp (κ*z) * (ρ {x | Real.exp z < perpetuity A x}).toReal)
      atTop (𝓝 (c * ((∫ x, ExcursionIncrement.inc κ (perpetuity A x - 1) ∂ρ)/κ))) := by
  let ν := actualMultiplier ρ A
  let μ := actualPerpetuityLaw ρ A
  let F := tiltedLog ν κ
  let U := actualPotential ρ A κ
  let Ψ := forcing ν μ κ
  let ψ : ℝ → ℝ := fun z => (Ψ z).toReal
  let T : ℝ → ℝ := fun z => (tail μ z).toReal
  have hA0 : Measurable (fun x => Real.toNNReal (A 0 x)) := measurable_real_toNNReal.comp (hA 0)
  have hH : Measurable (perpetuity A) :=
    ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval hA)
  have : IsProbabilityMeasure ν := by
    constructor
    change Measure.map _ ρ univ = 1
    rw [Measure.map_apply hA0 MeasurableSet.univ, preimage_univ, measure_univ]
  have : IsProbabilityMeasure μ := by
    constructor
    change Measure.map _ ρ univ = 1
    rw [Measure.map_apply hH MeasurableSet.univ, preimage_univ, measure_univ]
  let p := κ/2
  have hp : 0 < p := by dsimp [p]; linarith
  have hpk : p < κ := by dsimp [p]; linarith
  have hsub := ExcursionStrictMoment.subroot (A 0) (hA 0) (hn 0) hnot hp hpk hkI hroot
  have hr : (∫⁻ a, density κ a ∂ν) = 1 := by
    rw [actual_mass_moment A (hA 0) (hn 0) hkI, hroot, ENNReal.ofReal_one]
  have hsmall : (∫⁻ a, density p a ∂ν) < 1 := by
    rw [actual_mass_moment A (hA 0) (hn 0) hsub.1, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hsub.2
  have : IsProbabilityMeasure F := tiltedLog_prob ν hr
  have (n : ℕ) : IsFiniteMeasure (convolutionPowers F n) := by
    let _ := powers_prob F n
    infer_instance
  have : SFinite U := by
    change SFinite (Measure.sum (convolutionPowers F))
    infer_instance
  obtain ⟨M,hM,hcap⟩ := uniform_tilted_potential ν hp hpk hr hsmall
  have hcap' (b : ℝ) : U (Icc b (b+1)) ≤ (M.toNNReal:ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal hM]
    exact hcap b
  have hw (b : ℝ) : ∃ K : ℝ≥0, ∀ z, U (Ioc z (z+b)) ≤ (K:ℝ≥0∞) := by
    obtain ⟨K,hK⟩ := ExcursionWindowCap.bounded_width U M.toNNReal hcap' b
    exact ⟨K,fun z => (measure_mono Ioc_subset_Icc_self).trans (hK z)⟩
  have hf (z b : ℝ) : U (Ioc z (z+b)) ≠ ∞ := by
    obtain ⟨K,hK⟩ := hw b
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hK z)
  have hwin (b : ℝ) (_ : 0 < b) : ∃ K : ℝ, ∀ z, (U (Ioc z (z+b))).toReal ≤ K := by
    obtain ⟨K,hK⟩ := hw b
    exact ⟨_, fun z => ENNReal.toReal_mono ENNReal.coe_ne_top (hK z)⟩
  have hΨf (z : ℝ) : Ψ z ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hψeq (z : ℝ) : ENNReal.ofReal (ψ z) = Ψ z := ENNReal.ofReal_toReal (hΨf z)
  have hψm : Measurable ψ := (forcing_meas ν μ κ).ennreal_toReal
  have hψn (z : ℝ) : 0 ≤ ψ z := ENNReal.toReal_nonneg
  have hψmass := iid_forcing_mass A hA hn hi hd hnot hk hkI hroot
  have hψi : Integrable ψ := by
    refine ⟨hψm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hψn)).2 ?_⟩
    simp_rw [hψeq]
    exact hψmass.trans_lt ENNReal.ofReal_lt_top
  have hdH : ∀ᵐ x ∂ρ, 0 ≤ perpetuity A x - 1 := by
    filter_upwards [ExcursionAffine.ae_affine_identity A hA hn hi hd hnot hk hkI hroot] with x hx
    have h := mul_nonneg (hn 0 x) (show 0 ≤ perpetuity (fun i => A (i+1)) x from
      tsum_nonneg (fun _ => Finset.prod_nonneg (fun i _ => hn (i+1) x)))
    rw [hx, add_comm 1, add_sub_cancel_right]
    exact h
  have hdN : 0 ≤ ∫ x, ExcursionIncrement.inc κ (perpetuity A x - 1) ∂ρ := by
    apply integral_nonneg_of_ae
    filter_upwards [hdH] with x hx
    exact sub_nonneg.mpr (Real.rpow_le_rpow hx (by linarith) hk.le)
  have hψval : (∫ z, ψ z) = (∫ x, ExcursionIncrement.inc κ (perpetuity A x - 1) ∂ρ)/κ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hψn) hψm.aestronglyMeasurable]
    simp_rw [hψeq]
    rw [show (∫⁻ a, Ψ a) = _ from hψmass, ENNReal.toReal_ofReal (div_nonneg hdN hk.le)]
  have hTm : Measurable T := (tail_meas μ).ennreal_toReal
  have hTn (z : ℝ) : 0 ≤ T z := ENNReal.toReal_nonneg
  have hTmono : Antitone T := by
    intro x y hxy
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Ioi_subset_Ioi (Real.exp_le_exp.mpr hxy)))
  have hconv (z : ℝ) : ENNReal.ofReal (ExcursionRenewalDesmoothing.tilted κ T z) =
      ∫⁻ w, ENNReal.ofReal (ψ (z-w)) ∂U := by
    simp_rw [hψeq]
    change ENNReal.ofReal (Real.exp (κ*z) * (tail μ z).toReal) = _
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (show tail μ z ≠ ∞ from measure_ne_top μ _)]
    exact actual_iid_renewal_series A hA hn hi hd hnot hk hkI hroot z
  have h := ExcursionConvolutionWindow.renewal_tail_from_translated_windows U ψ T hψm hψi hψn
    hTm hTn hTmono hk.le c hconv hf hwin htrans
  rw [hψval] at h
  refine h.congr (fun z => ?_)
  unfold ExcursionRenewalDesmoothing.tilted
  change Real.exp (κ*z) * (Measure.map (perpetuity A) ρ (Ioi (Real.exp z))).toReal = _
  rw [Measure.map_apply hH measurableSet_Ioi]
  rfl

theorem tail_log_to_power {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (H : Ω → ℝ) (κ L : ℝ)
    (h : Tendsto (fun z => Real.exp (κ*z) * (ρ {x | Real.exp z < H x}).toReal) atTop (𝓝 L)) :
    Tendsto (fun y => y^κ * (ρ {x | y < H x}).toReal) atTop (𝓝 L) := by
  apply (h.comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  change Real.exp (κ * Real.log y) * (ρ {x | Real.exp (Real.log y) < H x}).toReal = _
  rw [Real.exp_log hy, Real.rpow_def_of_pos hy, mul_comm κ]

theorem tail_minus_one {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (H : Ω → ℝ) (κ L : ℝ)
    (h : Tendsto (fun y => y^κ * (ρ {x | y < H x}).toReal) atTop (𝓝 L)) :
    Tendsto (fun y => y^κ * (ρ {x | y < H x - 1}).toReal) atTop (𝓝 L) := by
  have hy : Tendsto (fun y : ℝ => y+1) atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [eventually_ge_atTop (r-1)] with y h
    linarith
  have hz : Tendsto (fun y : ℝ => 1 - (y+1)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_inv_atTop_zero.comp hy)
  have hp := (Real.continuousAt_rpow_const (1:ℝ) κ (Or.inl one_ne_zero)).tendsto.comp hz
  simp only [Real.one_rpow] at hp
  have hlim := hp.mul (h.comp hy)
  rw [one_mul] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy'
  have hpy : 0 < y+1 := by linarith
  have hh : (1-(y+1)⁻¹) = y/(y+1) := by field_simp; ring
  have he : {x | y+1 < H x} = {x | y < H x - 1} := by
    ext x; change y+1 < H x ↔ y < H x-1; constructor <;> intro h <;> linarith
  change (1-(y+1)⁻¹)^κ * ((y+1)^κ * (ρ {x | y+1 < H x}).toReal) = _
  rw [he, hh, Real.div_rpow hy'.le hpy.le, ← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpy _).ne']

end
end ExcursionRenewalEquation
