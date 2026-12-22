module

public import ExcursionRatioRemainder
public import ExcursionMixedPrefixLimit
public import ExcursionSecondMellinFactor

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ExcursionMellinRatioFactor
open ExcursionRatioRemainder ExcursionPerpetuityAtRoot

set_option maxHeartbeats 400000 in
theorem ratio_expect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (q s : Ω → ℝ) (mq : Measurable q) (ms : Measurable s)
    (hq : ∀ x, 0 ≤ q x) (hs : ∀ x, 0 < s x) (m j : ℕ)
    {k : ℝ} (hlo : (m:ℝ) < k) (hhi : k < (m:ℝ)+1)
    (hm : Integrable (fun x => (q x)^j*(s x)^(k-(j:ℝ))) μ) :
    let G := fun z : Ω × ℝ => ((q z.1/s z.1)^j * rem m j (s z.1*z.2))*z.2^(-1-k)
    Integrable G (μ.prod (volume.restrict (Ioi (0:ℝ)))) ∧
     (∫ y in Ioi (0:ℝ), ∫ x, G (x,y) ∂μ) =
       (∫ x, (q x)^j*(s x)^(k-(j:ℝ)) ∂μ) * (∫ y in Ioi (0:ℝ), rem m j y*y^(-1-k)) := by
  dsimp only
  let f := rem m j
  let G := fun z : Ω × ℝ => ((q z.1/s z.1)^j * f (s z.1*z.2))*z.2^(-1-k)
  have mf : Measurable f := by unfold f rem ratio ExcursionAnalyticB.P; fun_prop
  have hf0 : f 0 = 0 := by
    obtain ⟨C,hC,hB⟩ := near m j
    have h := hB 0 (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    simpa [f] using (show rem m j 0 = 0 from abs_nonpos_iff.mp (by simpa using h))
  have hR := (kernel_bounds m j hlo hhi).1
  have mG : Measurable G := (((mq.comp measurable_fst).div (ms.comp measurable_fst)).pow_const j
    |>.mul (mf.comp ((ms.comp measurable_fst).mul measurable_snd))).mul (measurable_snd.pow_const _)
  have ha (x : Ω) : (∫ y in Ioi (0:ℝ), ‖G (x,y)‖) =
      (q x)^j*(s x)^(k-(j:ℝ)) * (∫ y in Ioi (0:ℝ), |f y| * y^(-1-k)) := by
    rw [← ExcursionMellinScale.power_ratio_scale (fun y => |f y|) (hs x) j k]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hh : 0 ≤ (q x/s x)^j := pow_nonneg (div_nonneg (hq x) (hs x).le) _
    change ‖((q x/s x)^j*f (s x*y))*y^(-1-k)‖ = _
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hh,abs_of_nonneg (Real.rpow_nonneg (le_of_lt hy) (-1-k))]
  have hG : Integrable G (μ.prod (volume.restrict (Ioi (0:ℝ)))) := by
    apply (integrable_prod_iff mG.aestronglyMeasurable).2
    refine ⟨ae_of_all _ (fun x => ?_),?_⟩
    · have h := ExcursionMellinScale.integrable_scale f (hs x).le k hf0 hR
      simpa only [G,mul_assoc] using h.const_mul ((q x/s x)^j)
    · simp_rw [ha]
      exact hm.mul_const _
  refine ⟨hG,?_⟩
  change (∫ y in Ioi (0:ℝ), ∫ x, G (x,y) ∂μ) = _
  have hswap := integral_integral_swap (f := fun x y => G (x,y)) hG
  rw [← hswap]
  have he (x : Ω) : (∫ y in Ioi (0:ℝ), G (x,y)) =
      (q x)^j*(s x)^(k-(j:ℝ)) * (∫ y in Ioi (0:ℝ), f y * y^(-1-k)) := by
    unfold G
    exact ExcursionMellinScale.power_ratio_scale (q := q x) f (hs x) j k
  have hEQ := integral_congr_ae (μ := μ) (ae_of_all _ he)
  exact hEQ.trans (integral_mul_const _ _)

end ExcursionMellinRatioFactor
end
