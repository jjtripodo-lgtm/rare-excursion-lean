module

public import RareJumpMoment
public import RareDyadicShellSequence
public import RareCutoffExponentLimit

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace RareCutoffCompound

noncomputable def logDrift (h x : ℝ) : ℝ := Real.log (1+h*x) - h*x

theorem logDrift_integrable {κ R h : ℝ} (hk1 : 1 < κ) (hk2 : κ < 2)
    (hR : 0 ≤ R) (hh : 0 ≤ h) :
    Integrable (logDrift h) (RarePoissonIntensity.intensity κ R) := by
  have hb (x : ℝ) (hx : 0≤x) : |logDrift h x| = h*x - Real.log (1+h*x) := by
    have hp : 0 < 1+h*x := by positivity
    have hu := Real.log_le_sub_one_of_pos hp
    unfold logDrift
    rw [abs_of_nonpos (by linarith)]
    ring
  apply RareJumpMoment.integrable_of_two_power_bounds (p := 1) (C := h^2) (D := h)
    hk2 hk1 hR (logDrift h) (by unfold logDrift; fun_prop)
  · intro x hx
    rw [hb x hx.1.le]
    let y := h*x
    have hn : 0 ≤ y := mul_nonneg hh hx.1.le
    have hp : 0 < 1+y := by positivity
    have H := Real.one_sub_inv_le_log_of_pos hp
    have E : y - (1-(1+y)⁻¹) = y^2/(1+y) := by
      field_simp
      ring
    calc
      _ ≤ y - (1-(1+y)⁻¹) := sub_le_sub_left H y
      _ = y^2/(1+y) := E
      _ ≤ y^2 := div_le_self (sq_nonneg y) (by linarith)
      _ = h^2*x^2 := by dsimp [y]; ring
  · intro x hx
    have hpos : 0≤x := zero_le_one.trans (mem_Ioi.mp hx).le
    rw [Real.rpow_one,hb x hpos]
    exact sub_le_self _ (Real.log_nonneg (by nlinarith [mul_nonneg hh hpos]))

theorem cutoff_logDrift_tendsto {κ R h : ℝ} (hk1 : 1 < κ) (hk2 : κ < 2)
    (hR : 0 ≤ R) (hh : 0 ≤ h) :
    Tendsto (fun δ : ℝ => ∫ x, logDrift h x ∂levyCut κ R δ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, logDrift h x ∂RarePoissonIntensity.intensity κ R)) := by
  let μ := RarePoissonIntensity.intensity κ R
  have hi := logDrift_integrable hk1 hk2 hR hh
  have hpos : ∀ᵐ x ∂μ, 0 < x := (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (μ := volume) measurableSet_Ioi)
  simp only [levyCut, ← integral_indicator measurableSet_Ioi]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖logDrift h x‖)
    (Eventually.of_forall fun δ => hi.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun δ => ae_of_all _ fun x => ?_) hi.norm ?_
  · by_cases hx : x ∈ Ioi δ
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,norm_zero]
      exact norm_nonneg _
  · filter_upwards [hpos] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_lt_nhds hx).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with δ hδ
    exact (indicator_of_mem hδ _).symm

theorem delta_tendsto : Tendsto delta atTop (𝓝[>] (0:ℝ)) := by
  apply tendsto_inf.2
  exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    tendsto_principal.2 (Eventually.of_forall delta_pos)⟩

end RareCutoffCompound
