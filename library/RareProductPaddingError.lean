module

public import RareAncillaryPadding
public import RarePhysicalCapStationary

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal
namespace RareDensityLift
open RareHellingerProduct RareStripHellinger RareRawProductStrip

theorem sqH_le_abs {x y : ℝ} (hx : 0≤x) (hy : 0≤y) : sqH x y ≤ |x-y| := by
  have hA := Real.sq_sqrt hx
  have hB := Real.sq_sqrt hy
  have h₁ := Real.sqrt_nonneg x
  have h₂ := Real.sqrt_nonneg y
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    unfold sqH
    nlinarith only [hA,hB,mul_nonneg h₂ (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    unfold sqH
    nlinarith only [hA,hB,mul_nonneg h₁ (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]

theorem event_bound_product_signed_error {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (u v : ∀ i, E i → ℝ) (iu : ∀ i, Integrable (u i) (μ i)) (iv : ∀ i, Integrable (v i) (μ i))
    (hu : ∀ i x, 0≤u i x) (hv : ∀ i x, 0≤v i x)
    (hU : ∀ i, (∫ x, u i x ∂μ i)=1) (hV : ∀ i, (∫ x, v i x ∂μ i)=1)
    (S : Set ((i : I) → E i)) (mS : MeasurableSet S) :
    |(Measure.pi (fun i => (μ i).withDensity (fun x => ENNReal.ofReal (u i x)))).real S -
      (Measure.pi (fun i => (μ i).withDensity (fun x => ENNReal.ofReal (v i x)))).real S| ≤
      2*Real.sqrt (∑ i, ∫ x, |u i x-v i x| ∂μ i) := by
  rw [pi_withDensity_joint μ u iu hu hU,pi_withDensity_joint μ v iv hv hV]
  have h := event_diff_le_sqrt_cost (Measure.pi μ) (joint u) (joint v)
    (joint_integrable μ u iu) (joint_integrable μ v iv) (joint_nonneg u hu) (joint_nonneg v hv)
    (joint_unit μ u hU) (joint_unit μ v hV) S mS
  refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
  refine (joint_cost_le μ u v iu iv hu hv hU hV).trans ?_
  exact Finset.sum_le_sum fun i _ =>
    integral_mono ((cost_affinity (μ i) (u i) (v i) (iu i) (iv i) (hu i) (hv i)).1)
      (((iu i).sub (iv i)).abs) (fun x => sqH_le_abs (hu i x) (hv i x))

end RareDensityLift
