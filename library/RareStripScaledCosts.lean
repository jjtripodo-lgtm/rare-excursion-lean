module

public import RareStripExposureScale

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace RareStationaryStripBounds
open RareHellingerProduct RareStripHellinger RareStripExposureScale
variable {Ω : Type*} [MeasurableSpace Ω]

theorem heavy_width_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    (mZ : Measurable Z) (hn : ∀ᵐ w ∂μ, 0≤Z w)
    {a K k H D t : ℝ} (ha : 0<a) (ha1 : a≤1) (hK : 0≤K)
    (hk1 : 1<k) (hk2 : k<2) (hH : 1≤H) (hD : 1≤D)
    (ht : 0≤t) (htD : t≤H*D) (hu1 : t*a≤1/2)
    (hTail : ∀ x>0, μ {w | x<Z w} ≤ ENNReal.ofReal (K*x^(-k))) :
    cost μ (fun w => 1+(t*a)*(Z w-1)) (fun _ => 1) ≤
      (4*H^2*(1+K*2/(2-k)+K*(1+1/(k-1))))*D^2*a^k := by
  have hkA : 0≤a^k := Real.rpow_nonneg ha.le _
  have e₂ : 0<2-k := by linarith
  have e₁ : 0<k-1 := by linarith
  by_cases ht0 : t=0
  · simp [ht0,cost,sqH]
    positivity
  have hu : 0<t*a := mul_pos (lt_of_le_of_ne ht (Ne.symm ht0)) ha
  have hb := heavy_single_bound μ Z mZ hn hu hu1 hK hk1 hk2 hTail
  obtain ⟨eA,eB⟩ := heavy_scaled ha ha1 hD hH ht htD (by linarith : 0<k) hk2.le
  have eC := mul_le_mul_of_nonneg_left eB
      (show 0≤K*2/(2-k) from div_nonneg (by positivity) e₂.le)
  have eD := mul_le_mul_of_nonneg_left eB
      (show 0≤K*(1+1/(k-1)) from by positivity)
  refine hb.trans ?_
  convert mul_le_mul_of_nonneg_left (add_le_add (add_le_add eA eC) eD)
    (by norm_num : (0:ℝ)≤4) using 1 <;> ring

theorem critical_width_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    (mZ : Measurable Z) (hn : ∀ᵐ w ∂μ, 0≤Z w)
    {a K H D t : ℝ} (ha : 0<a) (hla : 1≤RareBlockBudgets.ℓ a) (hK : 0≤K)
    (hH : 1≤H) (hD : 1≤D) (ht : 0≤t) (htD : t≤H*D) (hu1 : t*a≤1/2)
    (hTail : ∀ x>0, μ {w | x<Z w} ≤ ENNReal.ofReal (K*x^(-(2:ℝ)))) :
    cost μ (fun w => 1+(t*a)*(Z w-1)) (fun _ => 1) ≤
      (4*H^2*(2+6*K))*D^2*(a^2*RareBlockBudgets.ℓ a) := by
  have hlog : 0≤RareBlockBudgets.ℓ a := by linarith
  by_cases ht0 : t=0
  · simp [ht0,cost,sqH]
    positivity
  have htpos : 0<t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hu := mul_pos htpos ha
  have hb := critical_single_bound μ Z mZ hn hu hu1 hK hTail
  obtain ⟨eA,eB⟩ := critical_scaled ha hla hD hH htpos htD
  have eC := mul_le_mul_of_nonneg_left eA hK
  have eD := mul_le_mul_of_nonneg_left eB hK
  have hbb := add_le_add (add_le_add eA eA) (add_le_add
    (mul_le_mul_of_nonneg_left eD (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left eC (by norm_num : (0:ℝ)≤2)))
  refine hb.trans ?_
  convert mul_le_mul_of_nonneg_left hbb (by norm_num : (0:ℝ)≤4) using 1 <;> ring

end RareStationaryStripBounds
