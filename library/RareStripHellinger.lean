module

public import ExcursionForcingBound
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace RareStripHellinger

noncomputable def sqH (u v : ℝ) := (Real.sqrt u-Real.sqrt v)^2

theorem discrepancy_min {u v : ℝ} (hu : 0 ≤ u) (hv : 1/2 ≤ v) :
    sqH u v ≤ min |u-v| (2*|u-v|^2) := by
  have hv0 : 0 ≤ v := by linarith
  have huS := Real.sqrt_nonneg u
  have hvS := Real.sqrt_nonneg v
  have hu2 := Real.sq_sqrt hu
  have hv2 := Real.sq_sqrt hv0
  have hfact : |u-v| =
      |Real.sqrt u-Real.sqrt v| * (Real.sqrt u+Real.sqrt v) := by
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt u+Real.sqrt v by positivity), ← abs_mul]
    congr 1
    nlinarith
  refine le_min ?_ ?_
  · unfold sqH
    rw [hfact, ← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)
  · unfold sqH
    rw [hfact, mul_pow, sq_abs]
    have hnorm : 1/2 ≤ (Real.sqrt u+Real.sqrt v)^2 := by
      nlinarith only [hv, hv2, mul_nonneg huS hvS, sq_nonneg (Real.sqrt u)]
    have hineq := mul_le_mul_of_nonneg_left hnorm (sq_nonneg (Real.sqrt u-Real.sqrt v))
    nlinarith only [hineq]

theorem linearization_power {u v p : ℝ} (hu : 0 ≤ u) (hv : 1/2 ≤ v)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) : sqH u v ≤ 2*|u-v|^p := by
  have H := discrepancy_min hu hv
  by_cases ha : |u-v| ≤ 1
  · have h := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (u-v)) ha (by linarith : 0 ≤ p) hp2
    have hh : |u-v|^2 ≤ |u-v|^p := by simpa only [Real.rpow_two] using h
    exact (H.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  · have hb := (lt_of_not_ge ha).le
    have h := Real.rpow_le_rpow_of_exponent_le hb hp1
    have hh : |u-v| ≤ |u-v|^p := by simpa only [Real.rpow_one] using h
    exact (H.trans (min_le_left _ _)).trans (hh.trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg (u-v)) p) (by norm_num)))

/-- Literal single-strip root-density cost after linearization, before averaging
over the actual visit likelihood Z. The heavy and critical integration split
is exactly at u Z = 1, not at an arbitrary truncation. -/
theorem single_strip_pointwise {u z : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1/2) (hz : 0 ≤ z) :
    sqH (1+u*(z-1)) 1 ≤ 4*(u^2+min ((u*z)^2) (u*z)) := by
  have hform : 0 ≤ 1+u*(z-1) := by
    nlinarith [mul_nonneg hu0 hz]
  have H := discrepancy_min hform (by norm_num : (1:ℝ)/2 ≤ 1)
  have hsub : 1+u*(z-1)-1 = u*z-u := by ring
  have hsub0 : 0 ≤ u*z := mul_nonneg hu0 hz
  rw [hsub] at H
  by_cases h : u*z ≤ 1
  · rw [min_eq_left (by nlinarith [mul_nonneg hsub0 (sub_nonneg.mpr h)])]
    have h' := H.trans (min_le_right _ _)
    rw [sq_abs] at h'
    nlinarith only [h',mul_nonneg hsub0 hu0,sq_nonneg u,sq_nonneg (u*z)]
  · have h1 := (lt_of_not_ge h).le
    rw [min_eq_right (by nlinarith [mul_nonneg hsub0 (sub_nonneg.mpr h1)])]
    have hs := (H.trans (min_le_left _ _)).trans (by
      exact abs_le.mpr ⟨by linarith,by linarith⟩ : |u*z-u| ≤ u*z+u)
    nlinarith only [hs, h1, hu, sq_nonneg u]

open MeasureTheory Set
open scoped ENNReal

/-- Heavy-tail single-strip integral at the already scaled law U=uZ. No density
or second moment of Z is needed. At U=1 the exact weak/strict cap convention
avoids double counting any atoms. -/
theorem heavy_strip_integral (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {u K κ : ℝ} (hu0 : 0 < u) (hu : u ≤ 1/2)
    (hK : 0 ≤ K) (hk1 : 1 < κ) (hk2 : κ < 2)
    (hpos : ∀ᵐ x ∂ρ, 0 ≤ x)
    (h : ∀ r > 0, ρ (Ioi r) ≤ ENNReal.ofReal (K*r^(-κ))) :
    (∫⁻ x, ENNReal.ofReal (sqH (1+x-u) 1) ∂ρ) ≤
    ENNReal.ofReal (4*(u^2 + K*2/(2-κ) + K*(1+1/(κ-1)))) := by
  let cap (x : ℝ) := (min x 1)^2
  let high (x : ℝ) := if 1<x then x else 0
  have hc (x : ℝ) : 0 ≤ cap x := sq_nonneg _
  have hh (x : ℝ) : 0 ≤ high x := by
    unfold high
    split <;> linarith
  have mcap : Measurable cap := (measurable_id.min measurable_const).pow_const 2
  have mhigh : Measurable high := measurable_id.ite measurableSet_Ioi measurable_const
  have inner (x : ℝ) (hx : 0 ≤ x) : sqH (1+x-u) 1 ≤ 4*(u^2+cap x+high x) := by
    have he : u*(x/u) = x := by rw [mul_comm, div_mul_cancel₀ _ hu0.ne']
    have e : 1+u*(x/u-1)=1+x-u := by rw [mul_sub, he, mul_one]; ring
    have hpt := single_strip_pointwise hu0.le hu (div_nonneg hx hu0.le)
    rw [he,e] at hpt
    refine hpt.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    by_cases hx1 : x≤1
    · simp only [cap, high, min_eq_left hx1, ite_eq_right (not_lt_of_ge hx1), add_zero]
      exact add_le_add_right (min_le_left _ _) _
    · have h1 := (lt_of_not_ge hx1).le
      simp only [cap, high, min_eq_right h1, ite_eq_left (lt_of_not_ge hx1), one_pow]
      linarith [min_le_right (x^2) x]
  have hcap := ExcursionForcingBound.cap_bound ρ hpos (by linarith : 0 < κ) hk2 hK h
  rw [show (fun x : ℝ => ENNReal.ofReal ((min x 1)^ (2:ℝ))) =
    (fun x => ENNReal.ofReal (cap x)) by ext x; rw [Real.rpow_two]] at hcap
  have hhigh := ExcursionForcingBound.high_bound ρ (by norm_num : (0:ℝ) < 1) hk1 hK h
  simp only [Real.rpow_one] at hhigh
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (4*(u^2+cap x+high x)) ∂ρ := by
      apply lintegral_mono_ae
      filter_upwards [hpos] with x hx
      exact ENNReal.ofReal_le_ofReal (inner x hx)
    _ = ENNReal.ofReal 4 * (ENNReal.ofReal (u^2) + (∫⁻ x, ENNReal.ofReal (cap x) ∂ρ) +
        ∫⁻ x, ENNReal.ofReal (high x) ∂ρ) := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ENNReal.ofReal_add (add_nonneg (sq_nonneg u) (hc _)) (hh _),
        ENNReal.ofReal_add (sq_nonneg u) (hc _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [lintegral_add_left
        (f := fun x => ENNReal.ofReal (u^2) + ENNReal.ofReal (cap x))
        (measurable_const.add mcap.ennreal_ofReal), lintegral_add_left
        (f := fun _ : ℝ => ENNReal.ofReal (u^2)) measurable_const,
        lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (u^2) + ENNReal.ofReal (K*2/(2-κ)) +
        ENNReal.ofReal (K*(1+1/(κ-1)))) := by
      exact mul_le_mul' le_rfl (add_le_add (add_le_add le_rfl hcap) hhigh)
    _ = _ := by
      rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  
end RareStripHellinger
