module

public import ExcursionUniformRemainder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace ExcursionResidualDerivative
noncomputable section
open ExcursionUniformRemainder ExcursionPhysicalCorrector ExcursionTaylorBridge

theorem actual_near_deriv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝 0,
      ∀ y ∈ Icc (0:ℝ) 1, |deriv (R μ A n t) y| ≤ C*y^n := by
  have h := actual_uniform_deriv μ A n (n+1) (by omega) hA hm
  obtain ⟨C,hC,hbound⟩ := h.bounded
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,physical_cancellation μ A n hA hm] with t hB h0
  have hM := repeated_mvt n (fun j => iteratedDeriv (j+1) (R μ A n t)) C hC
    (fun j _ y hy => strip_hasDeriv (j+1) (h.smooth t) (by linarith [hy.1]))
    (fun j hj => h0.2 ⟨j,hj⟩) hB
  simpa using hM

def dRatio (j : ℕ) (t y : ℝ) : ℝ :=
  ((j+1:ℕ):ℝ) * ((-(t+y)/(1+y))^j) * ((t-1)/(1+y)^2)

def dNegPow (j : ℕ) (y : ℝ) : ℝ :=
  -((j+1:ℕ):ℝ) * (-y)^j

def explicitD {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (t y : ℝ) : ℝ :=
  (1+y)⁻¹ + ∑ j : Fin n, -analyticCandidate n (moments μ A) (-t) j *
    (moments μ A j.val * dRatio j.val t y - dNegPow j.val y)

theorem derivative_ratio {t y : ℝ} (hy : -1 < y) :
    HasDerivAt (fun z : ℝ => (-(t+z)/(1+z))) ((t-1)/(1+y)^2) y := by
  have hden : 1+y ≠ 0 := by linarith
  have h := ((hasDerivAt_const y t).add (hasDerivAt_id y)).neg.div
    ((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y)) hden
  change HasDerivAt (fun z : ℝ => -(t+z)/(1+z)) _ y at h
  convert h using 1
  simp only [Pi.add_apply, Pi.neg_apply, id_eq]
  congr 1
  ring

theorem actual_hasDerivAt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (t y : ℝ) (hy : -1 < y) :
    HasDerivAt (R μ A n t) (explicitD μ A n t y) y := by
  rw [funext (original_rational_form μ A n hA t)]
  have h₁ : HasDerivAt (fun z : ℝ => Real.log (1+z)) ((1+y)⁻¹) y := by
    have h := ((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y)).log (by linarith : 1+y ≠ 0)
    simpa using h
  have h₂ (j : Fin n) :
      HasDerivAt (fun z => -analyticCandidate n (moments μ A) (-t) j *
        (moments μ A j.val * (-(t+z)/(1+z))^(j.val+1) - (-z)^(j.val+1)))
        (-analyticCandidate n (moments μ A) (-t) j *
          (moments μ A j.val * dRatio j.val t y - dNegPow j.val y)) y := by
    apply HasDerivAt.const_mul
    apply HasDerivAt.sub
    · apply HasDerivAt.const_mul
      have h := (derivative_ratio (t := t) hy).pow (j.val+1)
      change HasDerivAt (fun z : ℝ => (-(t+z)/(1+z))^(j.val+1)) _ y at h
      convert h using 1
      simp [dRatio]

    · have h := ((hasDerivAt_id y).neg).pow (j.val+1)
      change HasDerivAt (fun z : ℝ => (-z)^(j.val+1)) _ y at h
      convert h using 1
      simp only [dNegPow, Pi.neg_apply, Nat.add_sub_cancel, id_eq]
      ring
  exact ((h₁.add (HasDerivAt.fun_sum (fun j _ => h₂ j))).sub_const _)

theorem actual_far_deriv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝 0,
      ∀ y ≥ 1, |y * deriv (R μ A n t) y| ≤ C*y^n := by
  obtain ⟨D,hD,hd⟩ := coeff_local_bound n (moments μ A) hm
  let W (j : Fin n) : ℝ := D*((j.val+1:ℕ):ℝ)*(2*|moments μ A j.val|+1)
  have hW (j : Fin n) : 0 ≤ W j := by dsimp [W]; positivity
  let C := 1+∑ j : Fin n, W j
  have hC : 0 ≤ C := add_nonneg zero_le_one (Finset.sum_nonneg (fun j _ => hW j))
  refine ⟨C,hC,?_⟩
  have ht : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Icc (-1:ℝ) 1 :=
    mem_of_superset (Ioo_mem_nhds (by norm_num) (by norm_num)) Ioo_subset_Icc_self
  filter_upwards [ht,hd] with t ht hc y hy
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hden : 0 < 1+y := by linarith
  have hratio : |(-(t+y)/(1+y))| ≤ 1 := by
    rw [abs_div, abs_of_pos hden, abs_neg, div_le_iff₀ hden, one_mul, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hb : y*|(t-1)/(1+y)^2| ≤ 2 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg (1+y)), ← mul_div_assoc,
      div_le_iff₀ (sq_pos_of_pos hden)]
    have ht2 : |t-1| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
    have hyt := mul_le_mul_of_nonneg_left ht2 hy0
    nlinarith only [hyt, hy0, sq_nonneg y]
  have hyPow : 1 ≤ y^n := one_le_pow₀ hy
  have hTerm (j : Fin n) :
      |y*(-analyticCandidate n (moments μ A) (-t) j *
        (moments μ A j.val * dRatio j.val t y - dNegPow j.val y))| ≤ W j * y^n := by
    let k : ℝ := ((j.val+1:ℕ):ℝ)
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hR : y*|dRatio j.val t y| ≤ k*2 := by
      rw [dRatio,abs_mul,abs_mul,abs_of_nonneg hk,abs_pow]
      calc
        _ = (k*|(-(t+y)/(1+y))|^j.val)*(y*|(t-1)/(1+y)^2|) := by ring
        _ ≤ (k*1)*2 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hratio) hk
          · exact hb
          · positivity
          · positivity
        _ = _ := by ring
    have hP : y*|dNegPow j.val y| ≤ k*y^n := by
      rw [dNegPow,abs_mul,abs_neg,abs_of_nonneg hk,abs_pow,abs_neg,abs_of_nonneg hy0]
      calc
        _ = k*y^(j.val+1) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (Nat.succ_le_of_lt j.isLt)) hk
    have hInner : y*|moments μ A j.val * dRatio j.val t y-dNegPow j.val y| ≤
        k*(2*|moments μ A j.val|+1)*y^n := by
      calc
        _ ≤ y * (|moments μ A j.val * dRatio j.val t y|+|dNegPow j.val y|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hy0
        _ = |moments μ A j.val| *(y*|dRatio j.val t y|)+y*|dNegPow j.val y| := by
          rw [abs_mul]; ring
        _ ≤ |moments μ A j.val| *(k*2)+k*y^n :=
          add_le_add (mul_le_mul_of_nonneg_left hR (abs_nonneg _)) hP
        _ ≤ _ := by
          have hh := le_mul_of_one_le_right (show 0 ≤ |moments μ A j.val| *(k*2) by positivity) hyPow
          nlinarith only [hh]
    rw [abs_mul,abs_of_nonneg hy0,abs_mul,abs_neg]
    calc
      _ = |analyticCandidate n (moments μ A) (-t) j| *
          (y*|moments μ A j.val * dRatio j.val t y - dNegPow j.val y|) := by ring
      _ ≤ D * (k*(2*|moments μ A j.val|+1)*y^n) :=
        mul_le_mul (hc j) hInner (by positivity) hD
      _ = _ := by dsimp [k,W]; ring
  rw [(actual_hasDerivAt μ A n hA t y (by linarith)).deriv,explicitD,mul_add,
    Finset.mul_sum]
  have hfirst : |y*(1+y)⁻¹| ≤ y^n := by
    rw [← div_eq_mul_inv,abs_of_nonneg (div_nonneg hy0 hden.le)]
    exact ((div_le_one hden).2 (by linarith)).trans hyPow
  calc
    _ ≤ |y*(1+y)⁻¹| + |∑ j : Fin n, y * (-analyticCandidate n (moments μ A) (-t) j *
      (moments μ A j.val * dRatio j.val t y-dNegPow j.val y))| := abs_add_le _ _
    _ ≤ y^n + ∑ j : Fin n, W j*y^n := add_le_add hfirst
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => hTerm j)))
    _ = C*y^n := by dsimp [C]; rw [add_mul,one_mul,Finset.sum_mul]

end
end ExcursionResidualDerivative

namespace ExcursionResidualDerivative
noncomputable section
open ExcursionUniformRemainder ExcursionPhysicalCorrector ExcursionTaylorBridge

def g {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (t : ℝ) : ℝ → ℝ :=
  (Ioi (0:ℝ)).indicator (explicitD μ A n t)

theorem measurable_g {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (t : ℝ) : Measurable (g μ A n t) := by
  apply Measurable.indicator _ measurableSet_Ioi
  unfold explicitD
  refine (measurable_const.add measurable_id).inv.add
    (Finset.measurable_sum (M := ℝ) (Finset.univ : Finset (Fin n)) (fun j _ => ?_))
  unfold dRatio dNegPow
  fun_prop

theorem continuousAt_g {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) (y : ℝ) :
    ContinuousAt (fun t => g μ A n t y) 0 := by
  classical
  by_cases hy : 0 < y
  · have hs (j : Fin n) :
        ContinuousAt (fun t : ℝ => -analyticCandidate n (moments μ A) (-t) j *
          (moments μ A j.val*dRatio j.val t y-dNegPow j.val y)) 0 := by
      have hneg : Tendsto (fun t : ℝ => -t) (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
        simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
      have ha : ContinuousAt (fun t => analyticCandidate n (moments μ A) (-t) j) 0 := by
        have h1 : Tendsto (fun s => analyticCandidate n (moments μ A) s j) (𝓝 (0:ℝ))
            (𝓝 (analyticCandidate n (moments μ A) 0 j)) :=
          (corrector_analytic n _ hm j).continuousAt.tendsto
        simpa only [ContinuousAt, neg_zero, Function.comp_def] using h1.comp hneg
      apply ha.neg.mul
      apply ContinuousAt.sub _ continuousAt_const
      apply ContinuousAt.const_mul
      have hR : Continuous (fun t : ℝ => ((j.val+1:ℕ):ℝ) * ((-(t+y)/(1+y))^j.val) * ((t-1)/(1+y)^2)) := by fun_prop
      exact hR.continuousAt
    have hsum (s : Finset (Fin n)) :
        ContinuousAt (fun t : ℝ => ∑ j ∈ s, -analyticCandidate n (moments μ A) (-t) j *
          (moments μ A j.val*dRatio j.val t y-dNegPow j.val y)) 0 := by
      induction s using Finset.induction_on with
      | empty => simpa using (continuousAt_const (x := (0:ℝ)) (y := (0:ℝ)))
      | @insert i s hi ih => simpa only [Finset.sum_insert hi,← Pi.add_def] using (hs i).add ih
    simp only [g,indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy),explicitD]
    simpa only [← Pi.add_def] using (continuousAt_const (y := (1+y)⁻¹)).add (hsum Finset.univ)
  · simpa only [g,indicator_of_notMem (show y ∉ Ioi (0:ℝ) from hy)] using (continuousAt_const (x := (0:ℝ)) (y := (0:ℝ)))

theorem integral_g_eq_residual_sub {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) (n : ℕ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1)
    (t y : ℝ) (hy : 0 ≤ y) :
    (∫ x in Iio y, g μ A n t x ∂volume) = R μ A n t y - R μ A n t 0 := by
  rw [g,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi (0:ℝ) ∩ Iio y = Ioo 0 y := by ext x; rfl
  rw [he,← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy]
  have smooth := (actual_uniform_deriv μ A n 1 (by omega) hA hm).smooth t
  have hc : ContinuousOn (explicitD μ A n t) (Ioi (-1:ℝ)) :=
    (strip_deriv_continuous 1 smooth).congr (fun x hx =>
      by simpa using (actual_hasDerivAt μ A n hA t x hx).deriv.symm)
  have hsub : uIcc (0:ℝ) y ⊆ Ioi (-1:ℝ) := by
    rw [uIcc_of_le hy]
    intro x hx
    exact (by norm_num : (-1:ℝ) < 0).trans_le hx.1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => actual_hasDerivAt μ A n hA t x (hsub hx)) ((hc.mono hsub).intervalIntegrable)

/-- The precise derivative weights needed at a noninteger root:
`x^(n−κ)` near zero, and `x^(n−κ−1)` near infinity. -/
def dom (n : ℕ) (κ C : ℝ) (x : ℝ) : ℝ :=
  (Ioc (0:ℝ) 1).indicator (fun x => C*x^((n:ℝ)-κ)) x +
    (Ioi (1:ℝ)).indicator (fun x => C*x^((n:ℝ)-κ-1)) x

theorem integrable_dom (n : ℕ) {κ : ℝ} (hlo : (n:ℝ) < κ) (hhi : κ < (n:ℝ)+1)
    (C : ℝ) : Integrable (dom n κ C) := by
  have hr : -1 < (n:ℝ)-κ := by linarith
  have hp : (n:ℝ)-κ-1 < -1 := by linarith
  have a := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr).1.const_mul C
  have b := (integrableOn_Ioi_rpow_of_lt hp (show (0:ℝ) < 1 by norm_num)).const_mul C
  exact ((integrable_indicator_iff measurableSet_Ioc).2 a).add
    ((integrable_indicator_iff measurableSet_Ioi).2 b)

theorem eventual_dom {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) (n : ℕ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) (κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝 0,
      ∀ x : ℝ, |g μ A n t x| *x^(-κ) ≤ dom n κ C x := by
  obtain ⟨C₁,hC₁,hnear⟩ := actual_near_deriv μ A n hA hm
  obtain ⟨C₂,hC₂,hfar⟩ := actual_far_deriv μ A n hA hm
  let C := max C₁ C₂
  have hC : 0 ≤ C := hC₁.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [hnear,hfar] with t htnear htfar
  intro x
  by_cases hx : 0 < x
  · rw [g,indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx),← (actual_hasDerivAt μ A n hA t x ((by norm_num : (-1:ℝ) < 0).trans hx)).deriv]
    by_cases hb : x ≤ 1
    · have hx' : x ∈ Ioc (0:ℝ) 1 := ⟨hx,hb⟩
      have hh := (htnear x ⟨hx.le,hb⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (pow_nonneg hx.le _))
      rw [dom,indicator_of_mem hx',indicator_of_notMem (show x ∉ Ioi (1:ℝ) from not_lt_of_ge hb),add_zero]
      calc
        _ ≤ (C*x^n)*x^(-κ) := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hx.le _)
        _ = _ := by rw [mul_assoc,← Real.rpow_natCast,← Real.rpow_add hx,sub_eq_add_neg]
    · have hxb : 1 < x := lt_of_not_ge hb
      have hh := (htfar x hxb.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (pow_nonneg hx.le _))
      rw [abs_mul,abs_of_pos hx,mul_comm x] at hh
      have hh' := (le_div_iff₀ hx).2 hh
      rw [dom,indicator_of_notMem (show x ∉ Ioc (0:ℝ) 1 from fun h => hb h.2),
        indicator_of_mem (show x ∈ Ioi (1:ℝ) from hxb),zero_add]
      calc
        _ ≤ (C*x^n/x)*x^(-κ) := mul_le_mul_of_nonneg_right hh' (Real.rpow_nonneg hx.le _)
        _ = _ := by
          rw [div_eq_mul_inv,← Real.rpow_neg_one x,← Real.rpow_natCast,
            mul_assoc C,mul_assoc C, ← Real.rpow_add hx,← Real.rpow_add hx]
          congr 2
          ring
  · have hx₁ : x ∉ Ioc (0:ℝ) 1 := fun h => hx h.1
    have hx₂ : x ∉ Ioi (1:ℝ) := fun h => hx (zero_lt_one.trans h)
    simp only [g,indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx),abs_zero,zero_mul,
      dom,indicator_of_notMem hx₁,indicator_of_notMem hx₂,add_zero,le_refl]

end
end ExcursionResidualDerivative
