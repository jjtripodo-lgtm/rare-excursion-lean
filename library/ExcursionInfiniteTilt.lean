module

public import ExcursionForcingBound

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace ExcursionInfiniteTilt
noncomputable section

def envelope (s r y : ℝ) : ℝ :=
  (min y 1)^s + (if 1 < y then y else 0)^r

theorem measurable_envelope (s r : ℝ) : Measurable (envelope s r) := by
  exact ((measurable_id.min measurable_const).pow_const _).add
    ((measurable_id.ite (measurableSet_Ioi (a := (1:ℝ))) measurable_const).pow_const _)

theorem envelope_nonneg {s r y : ℝ} (hy : 0 ≤ y) : 0 ≤ envelope s r y := by
  exact add_nonneg (Real.rpow_nonneg (le_min hy zero_le_one) _)
    (Real.rpow_nonneg (by split <;> positivity) _)

theorem envelope_mono {s r x y : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hx : 0 ≤ x) (hxy : x ≤ y) :
    envelope s r x ≤ envelope s r y := by
  apply add_le_add (Real.rpow_le_rpow (le_min hx zero_le_one) (min_le_min_right _ hxy) hs)
  apply Real.rpow_le_rpow (by split <;> positivity) _ hr
  split_ifs with h1 h2 h2
  · exact hxy
  · exact (h2 (h1.trans_le hxy)).elim
  · exact hx.trans hxy
  · rfl

theorem envelope_integral_bound {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (Z : Ω → ℝ) (mZ : Measurable Z)
    (hZ : ∀ᵐ x ∂ρ, 0 ≤ Z x) {κ s r K : ℝ}
    (hr : 0 < r) (hrk : r < κ) (hks : κ < s) (hK : 0 ≤ K)
    (hTail : ∀ y > 0, ρ {x | y < Z x} ≤ ENNReal.ofReal (K*y^(-κ))) :
    Integrable (fun x => envelope s r (Z x)) ρ ∧
      (∫ x, envelope s r (Z x) ∂ρ) ≤
        K * (s/(s-κ) + (1+r/(κ-r))) := by
  let ν := Measure.map Z ρ
  have : IsProbabilityMeasure ν := by
    constructor
    rw [Measure.map_apply mZ MeasurableSet.univ, preimage_univ, measure_univ]
  have hnν : ∀ᵐ x ∂ν, 0 ≤ x := (ae_map_iff mZ.aemeasurable measurableSet_Ici).2 hZ
  have hbν (y : ℝ) (hy : 0 < y) : ν (Ioi y) ≤ ENNReal.ofReal (K*y^(-κ)) := by
    rw [Measure.map_apply mZ measurableSet_Ioi]
    exact hTail y hy
  let a : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((min x 1)^s)
  let b : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((if 1 < x then x else 0)^r)
  have ma : Measurable a := ((measurable_id.min measurable_const).pow_const _).ennreal_ofReal
  have mb : Measurable b := ((measurable_id.ite (measurableSet_Ioi (a := (1:ℝ))) measurable_const).pow_const _).ennreal_ofReal
  have ha := ExcursionForcingBound.cap_bound ν hnν (hr.trans hrk) hks hK hbν
  have hb := ExcursionForcingBound.high_bound ν hr hrk hK hbν
  change (∫⁻ x, a x ∂ν) ≤ _ at ha
  change (∫⁻ x, b x ∂ν) ≤ _ at hb
  rw [lintegral_map ma mZ] at ha
  rw [lintegral_map mb mZ] at hb
  have eN : ∀ᵐ x ∂ρ, 0 ≤ envelope s r (Z x) := hZ.mono fun _ hx => envelope_nonneg hx
  have eM := (measurable_envelope s r).comp mZ
  have hd : 0 < s-κ := sub_pos.mpr hks
  have hk : 0 < κ-r := sub_pos.mpr hrk
  have hs : 0 < s := (hr.trans hrk).trans hks
  have h1 : 0 ≤ K*s/(s-κ) := by positivity
  have h2 : 0 ≤ K*(1+r/(κ-r)) := by positivity
  have bound : (∫⁻ x, ENNReal.ofReal (envelope s r (Z x)) ∂ρ) ≤
      ENNReal.ofReal (K*(s/(s-κ)+(1+r/(κ-r)))) := by
    calc
      _ = ∫⁻ x, a (Z x) + b (Z x) ∂ρ := by
        apply lintegral_congr_ae
        filter_upwards [hZ] with x hx
        exact ENNReal.ofReal_add (Real.rpow_nonneg (le_min hx zero_le_one) _)
          (Real.rpow_nonneg (by split <;> positivity) _)
      _ = (∫⁻ x, a (Z x) ∂ρ) + (∫⁻ x, b (Z x) ∂ρ) := lintegral_add_left (ma.comp mZ) _
      _ ≤ _ := by
        have h := add_le_add ha hb
        rw [← ENNReal.ofReal_add h1 h2] at h
        convert h using 2 ; ring
  refine ⟨⟨eM.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal eN).2 (bound.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae eN eM.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- A vanishing affine tail eliminates every subcritical/supercritical residual
envelope after critical normalization. Only a large-tail split is required. -/
theorem normalized_zero {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (X : Ω → ℝ) (mX : Measurable X) (Y R : ℝ → Ω → ℝ)
    {κ s r C : ℝ} (hr : 0 < r) (hrk : r < κ) (hks : κ < s) (hC : 0 ≤ C)
    (hTail : Tendsto (fun y => y^κ * (ρ {x | y < X x}).toReal) atTop (𝓝 0))
    (hEvt : ∀ᶠ t in 𝓝[>] (0:ℝ), Measurable (R t) ∧
      ∀ᵐ x ∂ρ, 0 ≤ Y t x ∧ Y t x ≤ t*X x ∧ |R t x| ≤ C * envelope s r (Y t x)) :
    Tendsto (fun t => (∫ x, R t x ∂ρ)/t^κ) (𝓝[>] 0) (𝓝 0) := by
  have hκ : 0 < κ := hr.trans hrk
  have hs : 0 < s := hκ.trans hks
  have hd : 0 < s-κ := sub_pos.mpr hks
  let B := s/(s-κ)+(1+r/(κ-r))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε/(2*(C*B+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηsmall : C*B*η ≤ ε/2 := by
    dsimp [η]
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity : 0 < 2*(C*B+1)) (by norm_num : (0:ℝ) < 2)]
    nlinarith only [hε]
  have hEv := hTail.eventually (gt_mem_nhds hη)
  obtain ⟨L0,hL0⟩ := eventually_atTop.1 hEv
  let L : ℝ := max 1 L0
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hL0' : L0 ≤ L := le_max_right _ _
  have hevt1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/L :=
    (eventually_lt_nhds (one_div_pos.mpr hL)).filter_mono nhdsWithin_le_nhds
  have hpow : Tendsto (fun t : ℝ => (C*L^s)*t^(s-κ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (s-κ)
      (Or.inr hd.le)).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    simpa [Real.zero_rpow hd.ne'] using h.const_mul (C*L^s)
  have hevt2 := hpow.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hEvt,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),hevt1,hevt2] with
    t hRt ht htL htε
  have ht0 : 0 < t := ht
  have htL' : t*L < 1 := (lt_div_iff₀ hL).mp htL
  let Z : Ω → ℝ := fun x => if L < X x then t*X x else 0
  have mZ : Measurable Z := (measurable_const.mul mX).ite
    (measurableSet_lt measurable_const mX) measurable_const
  have hZ : ∀ᵐ x ∂ρ, 0 ≤ Z x := ae_of_all _ fun x => by
    unfold Z
    split
    · exact mul_nonneg ht0.le (hL.le.trans (le_of_lt ‹L < X x›))
    · exact le_rfl
  have hZT (y : ℝ) (hy : 0 < y) : ρ {x | y < Z x} ≤ ENNReal.ofReal ((η*t^κ)*y^(-κ)) := by
    let z := max L (y/t)
    have hz : 0 < z := hL.trans_le (le_max_left _ _)
    have hsub : {x | y < Z x} ⊆ {x | z < X x} := by
      intro x hx
      change y < (if L < X x then t*X x else 0) at hx
      change max L (y/t) < X x
      split at hx
      · exact max_lt_iff.mpr ⟨‹L < X x›, (div_lt_iff₀ ht0).2 (by simpa [mul_comm] using hx)⟩
      · exact (not_lt_of_ge hy.le hx).elim
    apply (measure_mono hsub).trans
    have hzE := hL0 z (hL0'.trans (le_max_left _ _))
    have hzR : (ρ {x | z < X x}).toReal ≤ η*z^(-κ) := by
      rw [Real.rpow_neg hz.le, ← div_eq_mul_inv]
      refine (le_div_iff₀ (Real.rpow_pos_of_pos hz _)).2 ?_
      simpa [mul_comm] using hzE.le
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (mul_nonneg (mul_nonneg hη.le (Real.rpow_nonneg ht0.le _)) (Real.rpow_nonneg hy.le _))).2
    calc
      _ ≤ η*z^(-κ) := hzR
      _ ≤ η*(y/t)^(-κ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (div_pos hy ht0) (le_max_right _ _) (neg_nonpos.mpr hκ.le)) hη.le
      _ = _ := by
        rw [Real.div_rpow hy.le ht0.le, Real.rpow_neg ht0.le, div_inv_eq_mul]
        ring
  obtain ⟨hZi,hZb⟩ := envelope_integral_bound ρ Z mZ hZ hr hrk hks
    (mul_nonneg hη.le (Real.rpow_nonneg ht0.le _)) hZT
  let G : Ω → ℝ := fun x => C*((t*L)^s + envelope s r (Z x))
  have hGi : Integrable G ρ := ((integrable_const _).add hZi).const_mul C
  have he : ∀ᵐ x ∂ρ, |R t x| ≤ G x := by
    filter_upwards [hRt.2,hZ] with x hx hz
    apply hx.2.2.trans
    apply mul_le_mul_of_nonneg_left _ hC
    by_cases hxL : L < X x
    · have hle : Y t x ≤ Z x := by simpa [Z,hxL] using hx.2.1
      exact (envelope_mono hs.le hr.le hx.1 hle).trans (le_add_of_nonneg_left (by positivity))
    · have hle : Y t x ≤ t*L := hx.2.1.trans
        (mul_le_mul_of_nonneg_left (le_of_not_gt hxL) ht0.le)
      have hE : envelope s r (t*L) = (t*L)^s := by
        simp [envelope,min_eq_left htL'.le, not_lt_of_ge htL'.le,Real.zero_rpow hr.ne']
      exact (envelope_mono hs.le hr.le hx.1 hle).trans
        (hE ▸ le_add_of_nonneg_right (envelope_nonneg hz))
  have hRi := hGi.mono' hRt.1.aestronglyMeasurable (by
    simpa only [Real.norm_eq_abs] using he)
  have hAbs : |∫ x, R t x ∂ρ| ≤ C*((t*L)^s+(η*t^κ)*B) := by
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae hRi.abs hGi he).trans ?_)
    dsimp only [G]
    rw [integral_const_mul,integral_add (integrable_const _) hZi,integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hZb _) hC
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
  have htK : 0 < t^κ := Real.rpow_pos_of_pos ht0 _
  have hEq : C*((t*L)^s+(η*t^κ)*B)/t^κ =
      (C*L^s)*t^(s-κ)+C*B*η := by
    rw [Real.mul_rpow ht0.le hL.le,Real.rpow_sub ht0]
    field_simp
  calc
    _ ≤ _ := div_le_div_of_nonneg_right hAbs htK.le
    _ = _ := hEq
    _ < ε := by
      change (C*L^s)*t^(s-κ) < ε/2 at htε
      linarith

end
end ExcursionInfiniteTilt
