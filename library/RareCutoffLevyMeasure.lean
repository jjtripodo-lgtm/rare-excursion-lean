module

public import RareCutoffCompound
public import RarePoissonIntensity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareCutoffCompound
noncomputable section

def normalization {E : Type*} [MeasurableSpace E] (μ : Measure E) : Measure E :=
  (μ univ)⁻¹ • μ

theorem normalization_probability {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] (h : μ univ ≠ 0) : IsProbabilityMeasure (normalization μ) := by
  constructor
  rw [normalization, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

def levyCut (κ R δ : ℝ) : Measure ℝ := (RarePoissonIntensity.intensity κ R).restrict (Ioi δ)

theorem levyCut_mass {κ R δ : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) (hδ : 0 < δ) :
    levyCut κ R δ univ = ENNReal.ofReal (R*δ^(-κ)/κ) := by
  rw [levyCut,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    RarePoissonIntensity.intensity_apply _ _ _ measurableSet_Ioi]
  have hset : Ioi δ ∩ Ioi (0:ℝ) = Ioi δ :=
    inter_eq_left.mpr (Ioi_subset_Ioi hδ.le)
  rw [hset]
  have hi : IntegrableOn (fun x : ℝ => R*x^(-1-κ)) (Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1-κ < -1) hδ).const_mul R
  have hp : 0 ≤ᵐ[volume.restrict (Ioi δ)] (fun x : ℝ => R*x^(-1-κ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg hR (Real.rpow_nonneg (hδ.trans hx).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp,integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : -1-κ < -1) hδ]
  congr 1
  rw [show -1-κ+1=-κ by ring]
  field_simp

theorem levyCut_finite {κ R δ : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) (hδ : 0 < δ) :
    IsFiniteMeasure (levyCut κ R δ) := ⟨by
  rw [levyCut_mass hκ hR hδ]
  exact ENNReal.ofReal_lt_top⟩

theorem levyCut_nonzero {κ R δ : ℝ} (hκ : 0 < κ) (hR : 0 < R) (hδ : 0 < δ) :
    levyCut κ R δ univ ≠ 0 := by
  rw [levyCut_mass hκ hR.le hδ]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

/-- Compensated compound-Poisson observation at any strict positive lower cutoff.
Both the count intensity and deterministic drift use the same truncated measure. -/
def levyLogLaw (κ R h δ : ℝ) : Measure ℝ :=
  let ν := levyCut κ R δ
  law (ν.real univ) (-(∫ x, h*x ∂ν)) (normalization ν) (fun x => Real.log (1+h*x))

theorem levyLogLaw_probability {κ R h δ : ℝ} (hκ : 0 < κ) (hR : 0 < R) (hδ : 0 < δ) :
    IsProbabilityMeasure (levyLogLaw κ R h δ) := by
  have := levyCut_finite hκ hR.le hδ
  have := normalization_probability (levyCut κ R δ) (levyCut_nonzero hκ hR hδ)
  unfold levyLogLaw
  dsimp only
  refine law_probability _ _ ENNReal.toReal_nonneg _ _ ?_

  fun_prop

end
end RareCutoffCompound
