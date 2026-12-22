module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace ExcursionMellinScale

/-- Scaling for the literal Mellin integral with the manuscript's exponent. -/
theorem scale (f : ℝ → ℝ) {s : ℝ} (hs : 0 < s) (k : ℝ) :
    (∫ y in Ioi (0:ℝ), f (s*y) * y^(-1-k)) =
      s^k * (∫ y in Ioi (0:ℝ), f y * y^(-1-k)) := by
  have hpoint (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) :
      f (s*y) * y^(-1-k) = s^(1+k) * (f (s*y) * (s*y)^(-1-k)) := by
    rw [Real.mul_rpow hs.le (le_of_lt hy)]
    calc
      _ = (s^(1+k)*s^(-1-k)) * (f (s*y) * y^(-1-k)) := by
        rw [← Real.rpow_add hs, show 1+k + (-1-k) = 0 by ring, Real.rpow_zero, one_mul]
      _ = _ := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul,
    integral_comp_mul_left_Ioi (fun y => f y * y^(-1-k)) 0 hs, mul_zero, smul_eq_mul]
  have hs' : s^(1+k) * s⁻¹ = s^k := by
    rw [show s⁻¹ = s^(-1:ℝ) by rw [Real.rpow_neg (show 0 ≤ s from hs.le),Real.rpow_one],
      ← Real.rpow_add hs, show 1+k + -1 = k by ring]
  rw [← mul_assoc, hs']

theorem integrable_scale (f : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) (k : ℝ) (hf0 : f 0 = 0)
    (h : IntegrableOn (fun y : ℝ => f y * y^(-1-k)) (Ioi 0)) :
    IntegrableOn (fun y : ℝ => f (s*y)*y^(-1-k)) (Ioi 0) := by
  rcases hs.eq_or_lt with hs | hs
  · subst s
    simp [hf0]
  let g : ℝ → ℝ := fun y => f y * y^(-1-k)
  have hi : Integrable ((Ioi (0:ℝ)).indicator g) := h.integrable_indicator measurableSet_Ioi
  have hcomp := hi.comp_mul_left' hs.ne'
  have hcomp' : IntegrableOn (fun y => g (s*y)) (Ioi 0) := by
    apply (integrable_indicator_iff measurableSet_Ioi).mp
    convert hcomp using 1
    funext y
    have he : s*y ∈ Ioi (0:ℝ) ↔ y ∈ Ioi (0:ℝ) := by
      simp [mem_Ioi,hs]
    by_cases hy : y ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem hy, indicator_of_mem (he.mpr hy)]
    · rw [indicator_of_notMem hy,indicator_of_notMem (fun hz => hy (he.mp hz))]
  apply (hcomp'.const_mul (s^(1+k))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  dsimp only [g]
  rw [Real.mul_rpow hs.le (le_of_lt hy)]
  calc
    _ = (s^(1+k)*s^(-1-k)) * (f (s*y) * y^(-1-k)) := by ring
    _ = _ := by rw [← Real.rpow_add hs, show 1+k + (-1-k) = 0 by ring, Real.rpow_zero, one_mul]

theorem scale_zero (f : ℝ → ℝ) (hf0 : f 0 = 0) {s : ℝ} (hs : 0 ≤ s) {k : ℝ} (hk : 0 < k) :
    (∫ y in Ioi (0:ℝ), f (s*y) * y^(-1-k)) =
      s^k * (∫ y in Ioi (0:ℝ), f y * y^(-1-k)) := by
  rcases hs.eq_or_lt with hs | hs
  · subst s
    simp [hf0,Real.zero_rpow hk.ne']
  exact scale f hs k

theorem scale_expect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (f : ℝ → ℝ) (mf : Measurable f) (hf0 : f 0 = 0) {k : ℝ} (hk : 0 < k)
    (hI : IntegrableOn (fun y : ℝ => f y * y^(-1-k)) (Ioi 0))
    (s : Ω → ℝ) (ms : Measurable s) (hs : ∀ x, 0 ≤ s x)
    (hsI : Integrable (fun x => (s x)^k) μ) :
    Integrable (fun z : Ω × ℝ => f (s z.1*z.2)*z.2^(-1-k)) (μ.prod (volume.restrict (Ioi 0))) ∧
    IntegrableOn (fun y : ℝ => ∫ x, f (s x*y)*y^(-1-k) ∂μ) (Ioi 0) ∧
     (∫ y in Ioi (0:ℝ), ∫ x, f (s x*y)*y^(-1-k) ∂μ) =
      (∫ x, (s x)^k ∂μ) * (∫ y in Ioi (0:ℝ), f y * y^(-1-k)) := by
  let G : Ω × ℝ → ℝ := fun z => f (s z.1*z.2)*z.2^(-1-k)
  have mG : Measurable G :=
    (mf.comp ((ms.comp measurable_fst).mul measurable_snd)).mul
      (measurable_snd.pow_const _)
  have hn (x : Ω) : (∫ y in Ioi (0:ℝ), ‖G (x,y)‖) =
      (s x)^k * (∫ y in Ioi (0:ℝ), |f y| * y^(-1-k)) := by
    rw [← scale_zero (fun y => |f y|) (by simp [hf0]) (hs x) hk]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp [G,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (le_of_lt hy) (-1-k))]
  have hG : Integrable G (μ.prod (volume.restrict (Ioi (0:ℝ)))) := by
    apply (integrable_prod_iff mG.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun x => integrable_scale f (hs x) k hf0 hI), ?_⟩
    simp_rw [hn]
    exact hsI.mul_const _
  refine ⟨hG,hG.integral_prod_right,?_⟩
  rw [← integral_integral_swap (show Integrable (Function.uncurry (fun x y => G (x,y)))
    (μ.prod (volume.restrict (Ioi (0:ℝ)))) from hG)]
  simp_rw [show ∀ x, (∫ y in Ioi (0:ℝ), G (x,y)) =
    (s x)^k * (∫ y in Ioi (0:ℝ), f y * y^(-1-k)) from fun x => scale_zero f hf0 (hs x) hk]
  exact integral_mul_const _ _

theorem power_ratio_scale (f : ℝ → ℝ) {s q : ℝ} (hs : 0 < s)
    (j : ℕ) (k : ℝ) :
    (∫ y in Ioi (0:ℝ), ((q/s)^j * f (s*y)) * y^(-1-k)) =
      q^j * s^(k-(j:ℝ)) * (∫ y in Ioi (0:ℝ), f y * y^(-1-k)) := by
  simp only [mul_assoc, integral_const_mul, scale _ hs, div_pow, Real.rpow_sub hs,
    Real.rpow_natCast]
  ring

end ExcursionMellinScale
end
