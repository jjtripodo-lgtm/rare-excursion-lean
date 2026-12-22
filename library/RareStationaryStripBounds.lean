module

public import RarePhysicalStripCost
public import RareCriticalStripCap

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareStationaryStripBounds
open RareHellingerProduct RareStripHellinger
variable {Ω : Type*} [MeasurableSpace Ω]

theorem scale_tail (μ : Measure Ω) (Z : Ω → ℝ) (mZ : Measurable Z)
    {u K k : ℝ} (hu : 0<u) (_hK : 0≤K) (_hk : 0≤k)
    (hTail : ∀ t>0, μ {w | t<Z w} ≤ ENNReal.ofReal (K*t^(-k))) :
    ∀ t>0, (μ.map (fun w => u*Z w)) (Ioi t) ≤ ENNReal.ofReal ((K*u^k)*t^(-k)) := by
  intro t ht
  rw [Measure.map_apply (mZ.const_mul _) measurableSet_Ioi]
  have eq : (fun w => u*Z w) ⁻¹' Ioi t = {w | t/u<Z w} := by
    ext w
    change t < u*Z w ↔ t/u<Z w
    rw [div_lt_iff₀ hu,mul_comm]
  rw [eq]
  refine (hTail (t/u) (div_pos ht hu)).trans_eq ?_
  rw [Real.div_rpow ht.le hu.le,Real.rpow_neg hu.le,div_inv_eq_mul]
  ring_nf

-- Bound elaboration of the literal density transport.
set_option maxHeartbeats 650000 in
private theorem cost_map (μ : Measure Ω) (Z : Ω → ℝ) (mZ : Measurable Z) (u : ℝ) :
    cost μ (fun w => 1+u*(Z w-1)) (fun _ => 1) =
      (∫⁻ x, ENNReal.ofReal (sqH (1+x-u) 1) ∂Measure.map (fun w => u*Z w) μ).toReal := by
  have mF : Measurable (fun x : ℝ => sqH (1+x-u) 1) :=
    ((((measurable_id.const_add (1:ℝ)).sub_const u).sqrt).sub measurable_const).pow_const 2
  have hn : ∀ᵐ w ∂μ, 0≤sqH (1+u*(Z w-1)) 1 := ae_of_all _ (fun _ => sq_nonneg _)
  have e (w : Ω) : (1+u*Z w-u)=1+u*(Z w-1) := by ring
  unfold cost
  rw [lintegral_map mF.ennreal_ofReal (mZ.const_mul _)]
  simp_rw [e]
  have mm : Measurable (fun w => sqH (1+u*(Z w-1)) 1) := by
    unfold sqH
    exact (((((mZ.sub_const 1).const_mul u).const_add 1).sqrt).sub measurable_const).pow_const 2
  exact integral_eq_lintegral_of_nonneg_ae hn mm.aestronglyMeasurable

theorem heavy_single_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    (mZ : Measurable Z) (hn : ∀ᵐ w ∂μ, 0≤Z w)
    {u K k : ℝ} (hu : 0<u) (hu1 : u≤1/2) (hK : 0≤K) (hk1 : 1<k) (hk2 : k<2)
    (hTail : ∀ t>0, μ {w | t<Z w} ≤ ENNReal.ofReal (K*t^(-k))) :
    cost μ (fun w => 1+u*(Z w-1)) (fun _ => 1) ≤
      4*(u^2+(K*u^k)*2/(2-k)+(K*u^k)*(1+1/(k-1))) := by
  let P := μ.map (fun w => u*Z w)
  have m := mZ.const_mul u
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance
  have hp : ∀ᵐ x ∂P, 0≤x := (ae_map_iff m.aemeasurable measurableSet_Ici).2
    (hn.mono fun _ hx => mul_nonneg hu.le hx)
  have hh := heavy_strip_integral P hu hu1 (mul_nonneg hK (Real.rpow_nonneg hu.le _)) hk1 hk2 hp
    (scale_tail μ Z mZ hu hK (by linarith) hTail)
  rw [cost_map μ Z mZ]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal ?_)
  positivity

theorem critical_single_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    (mZ : Measurable Z) (hn : ∀ᵐ w ∂μ, 0≤Z w)
    {u K : ℝ} (hu : 0<u) (hu1 : u≤1/2) (hK : 0≤K)
    (hTail : ∀ t>0, μ {w | t<Z w} ≤ ENNReal.ofReal (K*t^(-(2:ℝ)))) :
    cost μ (fun w => 1+u*(Z w-1)) (fun _ => 1) ≤
      4*(u^2+(u^2+2*(K*u^2)*Real.log u⁻¹)+(K*u^2)*(1+1/((2:ℝ)-1))) := by
  let P := μ.map (fun w => u*Z w)
  have m := mZ.const_mul u
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance
  have hp : ∀ᵐ x ∂P, 0≤x := (ae_map_iff m.aemeasurable measurableSet_Ici).2
    (hn.mono fun _ hx => mul_nonneg hu.le hx)
  have hh := RareCriticalStripCap.critical_strip_integral P hu hu1 (mul_nonneg hK (sq_nonneg u)) hp
    (by simpa only [Real.rpow_two] using scale_tail μ Z mZ hu hK (k:=2) (by norm_num) hTail)
  rw [cost_map μ Z mZ]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal ?_)
  have hl : 0≤Real.log u⁻¹ := Real.log_nonneg ((one_le_inv₀ hu).2 (by linarith))
  positivity

theorem regular_single_bound (μ : Measure Ω) (Z : Ω → ℝ) (mZ : Measurable Z)
    (hn : ∀ᵐ w ∂μ, 0≤Z w) (hI : Integrable (fun w => (Z w-1)^2) μ)
    {u : ℝ} (hu : 0≤u) (hu1 : u≤1) :
    cost μ (fun w => 1+u*(Z w-1)) (fun _ => 1) ≤
      2*u^2*(∫ w, (Z w-1)^2 ∂μ) := by
  unfold cost
  let F (w : Ω) := sqH (1+u*(Z w-1)) 1
  have mF : Measurable F := by
    unfold F sqH
    exact (((((mZ.sub_const 1).const_mul u).const_add 1).sqrt).sub measurable_const).pow_const 2
  have hi := hI.const_mul (2*u^2)
  have hle : ∀ᵐ w ∂μ, F w ≤ 2*u^2*(Z w-1)^2 := hn.mono fun w hw => by
    have hF : 0≤1+u*(Z w-1) := by nlinarith only [hu1,mul_nonneg hu hw]
    have h := (discrepancy_min hF (by norm_num : (1:ℝ)/2≤1)).trans (min_le_right _ _)
    rw [show 1+u*(Z w-1)-1 = u*(Z w-1) by ring, sq_abs,mul_pow] at h
    simpa only [F,mul_assoc] using h
  have hIF : Integrable F μ := hi.mono' mF.aestronglyMeasurable
    (hle.mono fun w hw => by
      rwa [Real.norm_of_nonneg (show 0≤F w from sq_nonneg _)])
  exact (integral_mono_ae hIF hi hle).trans_eq (integral_const_mul _ _)
end RareStationaryStripBounds
