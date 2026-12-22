module

public import RarePhysicalStripCost
public import RareRawProductStrip

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareDensityLift

theorem map_density_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) (v : Y → ℝ≥0∞) (mv : Measurable v) :
    (μ.withDensity (v ∘ f)).map f = ν.withDensity v := by
  ext S hS
  rw [Measure.map_apply hf.measurable hS,withDensity_apply _ (hf.measurable hS),
    withDensity_apply _ hS,← hf.map_eq,Measure.restrict_map hf.measurable hS,
    lintegral_map mv hf.measurable]
  rfl

theorem event_diff_L1 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : ∀ᵐ x ∂μ, 0≤f x) (hg₀ : ∀ᵐ x ∂μ, 0≤g x)
    (S : Set X) (hS : MeasurableSet S) :
    |(μ.withDensity (fun x => ENNReal.ofReal (f x))).real S -
      (μ.withDensity (fun x => ENNReal.ofReal (g x))).real S| ≤
      ∫ x, |f x-g x| ∂μ := by
  have hfS := ae_restrict_of_ae hf₀ (s := S)
  have hgS := ae_restrict_of_ae hg₀ (s := S)
  rw [measureReal_def,measureReal_def,withDensity_apply _ hS, withDensity_apply _ hS,
    ← integral_eq_lintegral_of_nonneg_ae hfS hf.restrict.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hgS hg.restrict.aestronglyMeasurable,
    ← integral_sub hf.restrict hg.restrict]
  have h := norm_integral_le_integral_norm (μ := μ.restrict S) (f-g)
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  exact integral_mono_measure (Measure.restrict_le_self (μ := μ))
    (ae_of_all _ fun _ => norm_nonneg _) (hf.sub hg).norm

/-- Lift a finite observation density onto an auxiliary null continuation and
compare it there with the stationary candidate. The output operation is the
actual forgetful map in both arms, not a map on latent states. -/
theorem projected_stationary_event {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : MeasurePreserving f μ ν)
    (u : Y → ℝ) (mu : Measurable u) (iu : Integrable u ν) (hu : ∀ᵐ y ∂ν, 0≤u y)
    (v : X → ℝ) (iv : Integrable v μ) (hv : ∀ᵐ x ∂μ, 0≤v x) (S : Set Y) (hS : MeasurableSet S) :
    |(ν.withDensity (fun y => ENNReal.ofReal (u y))).real S -
      ((μ.withDensity (fun x => ENNReal.ofReal (v x))).map f).real S| ≤
      ∫ x, |u (f x)-v x| ∂μ := by
  have eq := map_density_comp hf (fun y => ENNReal.ofReal (u y)) mu.ennreal_ofReal
  rw [← eq,measureReal_def,measureReal_def,Measure.map_apply hf.measurable hS,Measure.map_apply hf.measurable hS]
  exact event_diff_L1 μ (u ∘ f) v (hf.integrable_comp_of_integrable iu) iv
    (hf.quasiMeasurePreserving.ae hu) hv _ (hf.measurable hS)

end RareDensityLift
