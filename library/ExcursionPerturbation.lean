module

public import ExcursionNonlinearStationary
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

open MeasureTheory ProbabilityTheory Set
namespace ExcursionPerturbation
open ExcursionStationaryApproximation

theorem affine_error_exact {t a u : ℝ} (hu : 0 ≤ u) :
    affine t a u-step t a u = a*(t+u)*(u/(1+u)) := by
  unfold step affine
  have h : 1+u ≠ 0 := by linarith
  field_simp
  ring

theorem affine_error_bound {t a u : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    |affine t a u-step t a u| ≤ a*(t+u)*min u 1 := by
  have hden : 0 < 1+u := by linarith
  have hn : 0 ≤ a*(t+u) := mul_nonneg ha (add_nonneg ht hu)
  have h1 : u/(1+u) ≤ u := div_le_self hu (by linarith)
  have h2 : u/(1+u) ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  rw [affine_error_exact hu, abs_of_nonneg (mul_nonneg hn (div_nonneg hu hden.le))]
  exact mul_le_mul_of_nonneg_left (le_min h1 h2) hn

theorem perturbed_synchronous {t a x u : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hx : 0 ≤ x) (hu : 0 ≤ u) :
    |step t a x-affine t a u| ≤ a*|x-u| + a*(t+u)*min u 1 := by
  calc
    _ = |(step t a x - step t a u) - (affine t a u - step t a u)| := by ring_nf
    _ ≤ |step t a x-step t a u| + |affine t a u-step t a u| := by
      rw [sub_eq_add_neg]
      simpa only [abs_neg] using abs_add_le (step t a x-step t a u) (-(affine t a u-step t a u))
    _ ≤ _ := add_le_add (step_contractive ht ha hx hu) (affine_error_bound ht.1 ha hu)

theorem perturbed_synchronous_rpow {t a x u p : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    |step t a x-affine t a u|^p ≤
      a^p * |x-u|^p + a^p * ((t+u)*min u 1)^p := by
  let d := |x-u|
  let e := (t+u)*min u 1
  have hd : 0 ≤ d := abs_nonneg _
  have he : 0 ≤ e := mul_nonneg (add_nonneg ht.1 hu) (le_min hu zero_le_one)
  have hh := Real.rpow_le_rpow (abs_nonneg _) (perturbed_synchronous ht ha hx hu) hp
  have hs := Real.rpow_add_le_add_rpow (mul_nonneg ha hd) (mul_nonneg ha he) hp hp1
  change |step t a x-affine t a u|^p ≤ a^p * d^p + a^p * e^p
  rw [← Real.mul_rpow ha hd, ← Real.mul_rpow ha he]
  rw [mul_assoc] at hh
  exact hh.trans hs

theorem coupled_one_step_moment {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ν : Measure Ω) (μ : Measure Ξ) [SFinite ν] [SFinite μ]
    (a : Ξ → ℝ) (x u : Ω → ℝ) (t p : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : ∀ z, 0 ≤ a z) (hx : ∀ z, 0 ≤ x z) (hu : ∀ z, 0 ≤ u z)
    (hi : Integrable (fun z => |x z-u z|^p) ν)
    (he : Integrable (fun z => ((t+u z)*min (u z) 1)^p) ν)
    (hj : Integrable (fun z => (a z)^p) μ) :
    (∫ z : Ω × Ξ, |step t (a z.2) (x z.1)-affine t (a z.2) (u z.1)|^p ∂(ν.prod μ)) ≤
      (∫ z, |x z-u z|^p ∂ν) * (∫ z, (a z)^p ∂μ) +
      (∫ z, ((t+u z)*min (u z) 1)^p ∂ν) * (∫ z, (a z)^p ∂μ) := by
  rw [← integral_prod_mul, ← integral_prod_mul, ← integral_add (hi.mul_prod hj) (he.mul_prod hj)]
  refine integral_mono_of_nonneg (ae_of_all _ (fun z => Real.rpow_nonneg (abs_nonneg _) _))
    ((hi.mul_prod hj).add (he.mul_prod hj)) (ae_of_all _ (fun z => ?_))
  simpa only [Pi.add_apply, mul_comm] using
    perturbed_synchronous_rpow ht (ha z.2) (hx z.1) (hu z.1) hp hp1

theorem stationary_coupling_absorb {D E m : ℝ} (hm : m < 1) (h : D ≤ D*m + E*m) :
    D ≤ (m/(1-m))*E := by
  have hM : 0 < 1-m := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hM]
  linarith


theorem perturbation_envelope {t u p : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : 0 ≤ u) (hp : 0 ≤ p) :
    ((t+u)*min u 1)^p ≤
      (if u ≤ t then (2:ℝ)^p * t^(2*p) else
        if u ≤ 1 then (2:ℝ)^p * u^(2*p) else (2:ℝ)^p * u^p) := by
  have hn : 0 ≤ (t+u)*min u 1 := mul_nonneg (add_nonneg ht.1 hu) (le_min hu zero_le_one)
  by_cases hut : u ≤ t
  · simp only [hut, ↓reduceIte]
    rw [Real.rpow_mul ht.1, Real.rpow_two, ← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow hn _ hp
    rw [min_eq_left (hut.trans ht.2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hut) (add_nonneg ht.1 hu)]
  · simp only [hut, ↓reduceIte]
    have htu := (lt_of_not_ge hut).le
    by_cases hu1 : u ≤ 1
    · simp only [hu1, ↓reduceIte]
      rw [Real.rpow_mul hu, Real.rpow_two, ← Real.mul_rpow (by norm_num) (by positivity)]
      apply Real.rpow_le_rpow hn _ hp
      rw [min_eq_left hu1]
      nlinarith [mul_nonneg (sub_nonneg.mpr htu) hu]
    · simp only [hu1, ↓reduceIte]
      rw [← Real.mul_rpow (by norm_num) hu]
      apply Real.rpow_le_rpow hn _ hp
      rw [min_eq_right (lt_of_not_ge hu1).le]
      linarith
end ExcursionPerturbation
