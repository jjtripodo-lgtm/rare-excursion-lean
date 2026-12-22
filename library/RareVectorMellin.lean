module

public import RareVectorTailTest
public import ExcursionPositivePowerTail
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace RareVectorMellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem scale (f : ℝ → E) (hf0 : f 0 = 0) {s k : ℝ} (hs : 0 ≤ s) (hk : 0 < k) :
    (∫ y in Ioi (0:ℝ), y^(-1-k) • f (s*y)) =
      s^k • (∫ y in Ioi (0:ℝ), y^(-1-k) • f y) := by
  rcases hs.eq_or_lt with hs | hs
  · subst s
    simp [hf0,Real.zero_rpow hk.ne']
  have hpoint (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) :
      y^(-1-k) • f (s*y) = s^(1+k) • ((s*y)^(-1-k) • f (s*y)) := by
    rw [Real.mul_rpow hs.le (le_of_lt hy),smul_smul,← mul_assoc,
      ← Real.rpow_add hs,show 1+k+(-1-k)=0 by ring,Real.rpow_zero,one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_smul,
    integral_comp_mul_left_Ioi (fun y => y^(-1-k) • f y) 0 hs, mul_zero,smul_smul]
  have he : s^(1+k)*s⁻¹ = s^k := by
    rw [show s⁻¹ = s^(-1:ℝ) by rw [Real.rpow_neg hs.le,Real.rpow_one],
      ← Real.rpow_add hs,show 1+k + -1 = k by ring]
  rw [he]

-- Bounded budget for elaborating the nested restrictions and vector integrals.
set_option maxHeartbeats 300000 in

/-- The exact vector-valued primitive/Pareto relation, via Fubini. -/
theorem primitive_mellin (f g : ℝ → E) (mg : Measurable g) {k : ℝ} (hk : 0 < k)
    (hI : IntegrableOn (fun x : ℝ => ‖g x‖ * x^(-k)) (Ioi 0))
    (hF : ∀ y > 0, f y = ∫ x in Ioo 0 y, g x) :
    IntegrableOn (fun y : ℝ => y^(-1-k) • f y) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), x^(-k) • g x) =
      k • (∫ y in Ioi (0:ℝ), y^(-1-k) • f y) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let w (x : ℝ) := ENNReal.ofReal (x^(-1-k))
  have mw : Measurable w := (measurable_id.pow_const _).ennreal_ofReal
  let ρ := ν.withDensity w
  let : SigmaFinite ν := (inferInstance : SigmaFinite ((volume : Measure ℝ).restrict (Ioi (0:ℝ))))
  let : SigmaFinite ρ := MeasureTheory.SigmaFinite.withDensity_ofReal (μ := ν)
    (fun y : ℝ => y^(-1-k))
  let gp := (Ioi (0:ℝ)).indicator g
  have mgp : Measurable gp := mg.indicator measurableSet_Ioi
  have ht (x : ℝ) (hx : 0 < x) : ρ (Ioi x) = ENNReal.ofReal (x^(-k)/k) := by
    rw [withDensity_apply _ measurableSet_Ioi]
    exact ExcursionPositivePowerTail.power_tail_lintegral hk hx
  have htail (x : ℝ) (hx : 0 < x) : (ρ (Ioi x)).toReal = x^(-k)/k := by
    rw [ht x hx,ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg hx.le _) hk.le)]
  have hp (y : ℝ) (hy : 0 < y) : (∫ x in Iio y, gp x) = f y := by
    rw [hF y hy, show gp = (Ioi (0:ℝ)).indicator g from rfl,
      integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,Ioi_inter_Iio]
  have hnorm : Integrable (fun x => ‖gp x‖ * (ρ {y | x < id y}).toReal) := by
    refine (integrable_indicator_iff measurableSet_Ioi).2 (hI.div_const k) |>.congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.div_apply]
    change (Ioi (0:ℝ)).indicator (fun z => ‖g z‖ * z^(-k) / k) x = ‖gp x‖ * (ρ {y | x < id y}).toReal
    by_cases hx : x ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem hx,show gp x = g x from indicator_of_mem hx _,show {y | x < id y} = Ioi x from rfl,
        htail x hx,mul_div_assoc]
    · simp [gp,indicator_of_notMem hx]
  have h := RareVectorTailTest.weighted_layer_cake ρ id measurable_id gp mgp
    (fun x hne => by
      have hx : x ∈ Ioi (0:ℝ) := by by_contra h; exact hne (indicator_of_notMem h _)
      rw [show {y | x < id y} = Ioi x from rfl, ht x hx]
      exact ENNReal.ofReal_ne_top) hnorm
  have hAEν : ∀ᵐ y ∂ν, 0 < y := ae_restrict_mem measurableSet_Ioi
  have hAEρ : ∀ᵐ y ∂ρ, 0 < y := (withDensity_absolutelyContinuous ν w).ae_le hAEν
  have hfg : (fun y => ∫ x in Iio y, gp x) =ᵐ[ρ] f :=
    hAEρ.mono (fun y hy => hp y hy)
  have hFi : Integrable f ρ := h.1.congr hfg
  have hdensity : ∀ᵐ y ∂ν, w y < ⊤ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have hI' := (integrable_withDensity_iff_integrable_smul' mw hdensity).mp hFi
  have hwe : (fun y => (w y).toReal • f y) =ᵐ[ν] fun y => y^(-1-k) • f y :=
    hAEν.mono fun y hy => by dsimp only [w]; rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hy.le _)]
  refine ⟨hI'.congr hwe,?_⟩
  have hh := h.2
  dsimp only [id_eq] at hh
  rw [integral_congr_ae hfg,
    integral_withDensity_eq_integral_toReal_smul mw hdensity,
    integral_congr_ae hwe] at hh
  have er : (∫ x, (ρ {y | x < y}).toReal • gp x) =
      k⁻¹ • ∫ x in Ioi (0:ℝ), x^(-k) • g x := by
    rw [← integral_smul, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change (ρ {y | x < y}).toReal • gp x = (Ioi (0:ℝ)).indicator (fun z => k⁻¹ • z^(-k) • g z) x
    by_cases hx : x ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem hx,show gp x = g x from indicator_of_mem hx _,
        show {y | x < y} = Ioi x from rfl, htail x hx,smul_smul]
      congr 1
      ring
    · simp [gp,indicator_of_notMem hx]
  rw [er] at hh
  change _ = k • (∫ y, y^(-1-k) • f y ∂ν)
  rw [hh,smul_smul,mul_inv_cancel₀ hk.ne',one_smul]

end RareVectorMellin
end
