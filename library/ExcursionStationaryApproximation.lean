module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Filter MeasureTheory
open scoped Topology
namespace ExcursionStationaryApproximation

noncomputable def step (t a x : ℝ) : ℝ := a * (t+x)/(1+x)

theorem step_nonneg {t a x : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    0 ≤ step t a x :=
  div_nonneg (mul_nonneg ha (add_nonneg ht hx)) (by linarith)

theorem step_difference {t a x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    step t a x - step t a y = a*(1-t)*(x-y)/((1+x)*(1+y)) := by
  unfold step
  have h1 : 1+x ≠ 0 := by linarith
  have h2 : 1+y ≠ 0 := by linarith
  field_simp
  ring

theorem step_contractive {t a x y : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |step t a x - step t a y| ≤ a * |x-y| := by
  have h1 : 0 ≤ 1-t := by linarith [ht.2]
  have h2 : 1 ≤ (1+x)*(1+y) := by nlinarith [mul_nonneg hx hy]
  have h3 : 0 < (1+x)*(1+y) := by linarith
  rw [step_difference hx hy, abs_div, abs_mul, abs_mul, abs_of_nonneg ha,
    abs_of_nonneg h1, abs_of_pos h3]
  apply (div_le_iff₀ h3).mpr
  calc
    _ ≤ (a*1)*|x-y| := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [ht.1]) ha) (abs_nonneg _)
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left h2 (mul_nonneg ha (abs_nonneg (x-y)))

noncomputable def iter (t : ℝ) (l : List ℝ) (x : ℝ) : ℝ := l.foldl (fun y a => step t a y) x
noncomputable def affine (t a x : ℝ) : ℝ := a*(t+x)
noncomputable def affineIter (t : ℝ) (l : List ℝ) (x : ℝ) : ℝ := l.foldl (fun y a => affine t a y) x
noncomputable def affineOffset : List ℝ → ℝ
  | [] => 0
  | a :: l => a*l.prod + affineOffset l

theorem affineIter_exact (t : ℝ) (l : List ℝ) (x : ℝ) :
    affineIter t l x = t*affineOffset l+l.prod*x := by
  induction l generalizing x with
  | nil => simp [affineIter, affineOffset]
  | cons a l ih =>
      change affineIter t l (affine t a x) = _
      rw [ih, affineOffset, List.prod_cons]
      unfold affine
      ring

theorem finite_contraction (t : ℝ) (l : List ℝ) (x y : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hl : ∀ a ∈ l, 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |iter t l x - iter t l y| ≤ l.prod * |x-y| := by
  induction l generalizing x y with
  | nil => simp [iter]
  | cons a l ih =>
      have ha := hl a (by simp)
      have hl' : ∀ b ∈ l, 0 ≤ b := fun b hb => hl b (List.mem_cons_of_mem _ hb)
      have hp : 0 ≤ l.prod := List.prod_nonneg hl'
      change |iter t l (step t a x) - iter t l (step t a y)| ≤ (a*l.prod)*|x-y|
      calc
        _ ≤ l.prod*|step t a x-step t a y| := ih _ _ hl'
          (step_nonneg ht.1 ha hx) (step_nonneg ht.1 ha hy)
        _ ≤ l.prod*(a*|x-y|) := mul_le_mul_of_nonneg_left (step_contractive ht ha hx hy) hp
        _ = _ := by ring

theorem finite_affine_domination (t : ℝ) (l : List ℝ) (x y : ℝ)
    (ht : 0 ≤ t) (hl : ∀ a ∈ l, 0 ≤ a) (hx : 0 ≤ x) (hxy : x ≤ y) :
    iter t l x ≤ t*affineOffset l+l.prod*y := by
  rw [← affineIter_exact]
  induction l generalizing x y with
  | nil => exact hxy
  | cons a l ih =>
      have ha := hl a (by simp)
      change iter t l (step t a x) ≤ affineIter t l (affine t a y)
      apply ih _ _ (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (step_nonneg ht ha hx)
      unfold step affine
      calc
        _ ≤ a*(t+x) := (div_le_iff₀ (by linarith)).2 (by
          nlinarith [mul_nonneg (mul_nonneg ha (add_nonneg ht hx)) hx])
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hxy _) ha

theorem finite_steps_exchange {ι : Type*} {L : Filter ι}
    (f : ι → ℝ) (g : ℕ → ι → ℝ) (b : ℕ → ℝ) (z C q : ℝ)
    (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (herr : ∀ n, ∀ᶠ t in L, |f t-g n t| ≤ C*q^n)
    (hdepth : ∀ n, Tendsto (g n) L (𝓝 (b n)))
    (hlim : Tendsto b atTop (𝓝 z)) :
    Tendsto f L (𝓝 z) := by
  have hq : Tendsto (fun n : ℕ => C*q^n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  rw [Metric.tendsto_nhds] at hlim hq ⊢
  intro ε hε
  have h₁ := hq (ε/3) (by positivity)
  have h₂ := hlim (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (h₁.and h₂)
  have hN₁ := (hN N le_rfl).1
  have hN₂ := (hN N le_rfl).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC (pow_nonneg hq0 _))] at hN₁
  rw [Real.dist_eq] at hN₂
  have hg := (Metric.tendsto_nhds.mp (hdepth N)) (ε/3) (by positivity)
  filter_upwards [herr N, hg] with t ht hu
  rw [Real.dist_eq] at hu ⊢
  have htri := abs_add_le (f t - g N t) (g N t - b N)
  have htri' := abs_add_le (f t - b N) (b N-z)
  rw [show f t-g N t+(g N t-b N) = f t-b N by ring] at htri
  rw [show f t-b N+(b N-z) = f t-z by ring] at htri'
  linarith


theorem one_step_p_moment {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ν : Measure Ω) (μ : Measure Ξ) [SFinite ν] [SFinite μ]
    (a : Ξ → ℝ) (x y : Ω → ℝ) (t p : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hp : 0 ≤ p)
    (ha : ∀ z, 0 ≤ a z) (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z)
    (hi : Integrable (fun z => |x z-y z|^p) ν)
    (hj : Integrable (fun z => (a z)^p) μ) :
    (∫ z : Ω × Ξ, |step t (a z.2) (x z.1)-step t (a z.2) (y z.1)|^p ∂(ν.prod μ)) ≤
      (∫ z, |x z-y z|^p ∂ν) * (∫ z, (a z)^p ∂μ) := by
  rw [← integral_prod_mul]
  refine integral_mono_of_nonneg (ae_of_all _ (fun z => Real.rpow_nonneg (abs_nonneg _) _)) (hi.mul_prod hj)
    (ae_of_all _ (fun z => ?_))
  have h := Real.rpow_le_rpow (abs_nonneg _) (step_contractive ht (ha z.2) (hx z.1) (hy z.1)) hp
  rw [Real.mul_rpow (ha z.2) (abs_nonneg _), mul_comm] at h
  exact h

theorem bounded_lipschitz_holder (g : ℝ → ℝ) (L B p : ℝ)
    (hL0 : 0 ≤ L) (hB0 : 0 ≤ B) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hL : ∀ x y, |g x-g y| ≤ L*|x-y|)
    (hB : ∀ x, |g x| ≤ B) (x y : ℝ) :
    |g x-g y| ≤ max L (2*B)*|x-y|^p := by
  let d := |x-y|
  have hd : 0 ≤ d := abs_nonneg _
  have hbd : |g x-g y| ≤ 2*B := by
    have h := abs_add_le (g x) (-g y)
    rw [abs_neg] at h
    rw [← sub_eq_add_neg] at h
    linarith [hB x, hB y]
  by_cases hh : d ≤ 1
  · have hpow : d ≤ d^p := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' hd hh hp hp1
    exact (hL x y).trans (mul_le_mul (le_max_left _ _) hpow hd
      (hL0.trans (le_max_left _ _)))
  · have hpow : 1 ≤ d^p := Real.one_le_rpow (le_of_lt (lt_of_not_ge hh)) hp
    exact hbd.trans (by
      simpa only [mul_one] using (mul_le_mul (le_max_right _ _) hpow zero_le_one
        ((mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB0).trans (le_max_right L (2*B)))))


theorem bounded_test_transfer {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (Y Z : Ω → ℝ) (test : ℝ → ℝ) (L B p : ℝ)
    (hL0 : 0 ≤ L) (hB0 : 0 ≤ B) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hL : ∀ x y, |test x-test y| ≤ L*|x-y|)
    (hB : ∀ x, |test x| ≤ B)
    (hY : Integrable (fun ω => test (Y ω)) ν) (hZ : Integrable (fun ω => test (Z ω)) ν)
    (hYZ : Integrable (fun ω => |Y ω - Z ω|^p) ν) :
    |(∫ ω, test (Y ω) ∂ν) - (∫ ω, test (Z ω) ∂ν)| ≤
      max L (2*B) * ∫ ω, |Y ω - Z ω|^p ∂ν := by
  rw [← integral_const_mul]
  rw [← integral_sub hY hZ]
  calc
    _ ≤ ∫ ω, |test (Y ω)-test (Z ω)| ∂ν := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := ν) (f := fun ω => test (Y ω)-test (Z ω)))
    _ ≤ _ := integral_mono_of_nonneg (ae_of_all _ (fun ω => abs_nonneg _))
      (hYZ.const_mul _) (ae_of_all _ (fun ω =>
        bounded_lipschitz_holder test L B p hL0 hB0 hp hp1 hL hB (Y ω) (Z ω)))

theorem one_step_test_law {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ν : Measure Ω) (μ : Measure Ξ) [SFinite ν] [SFinite μ]
    (a : Ξ → ℝ) (x y : Ω → ℝ) (t p : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : ∀ z, 0 ≤ a z) (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z)
    (hi : Integrable (fun z => |x z-y z|^p) ν)
    (hj : Integrable (fun z => (a z)^p) μ)
    (test : ℝ → ℝ) (L B : ℝ) (hL0 : 0 ≤ L) (hB0 : 0 ≤ B)
    (hL : ∀ x y, |test x-test y| ≤ L*|x-y|) (hB : ∀ x, |test x| ≤ B)
    (hgx : Integrable (fun z : Ω × Ξ => test (step t (a z.2) (x z.1))) (ν.prod μ))
    (hgy : Integrable (fun z : Ω × Ξ => test (step t (a z.2) (y z.1))) (ν.prod μ)) :
    |(∫ z : Ω × Ξ, test (step t (a z.2) (x z.1)) ∂(ν.prod μ)) -
      (∫ z : Ω × Ξ, test (step t (a z.2) (y z.1)) ∂(ν.prod μ))| ≤
      max L (2*B) * ((∫ z, |x z-y z|^p ∂ν) * (∫ z, (a z)^p ∂μ)) := by
  rw [← integral_sub hgx hgy, ← integral_prod_mul, ← integral_const_mul]
  calc
    _ ≤ ∫ z : Ω × Ξ, |test (step t (a z.2) (x z.1)) - test (step t (a z.2) (y z.1))| ∂(ν.prod μ) := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := ν.prod μ)
          (f := fun z : Ω × Ξ => test (step t (a z.2) (x z.1)) - test (step t (a z.2) (y z.1))))
    _ ≤ _ := by
      refine integral_mono_of_nonneg (ae_of_all _ (fun z => abs_nonneg _))
        ((hi.mul_prod hj).const_mul _) (ae_of_all _ (fun z => ?_))
      refine (bounded_lipschitz_holder test L B p hL0 hB0 hp hp1 hL hB _ _).trans ?_
      apply mul_le_mul_of_nonneg_left _ (hL0.trans (le_max_left _ _))
      have h := Real.rpow_le_rpow (abs_nonneg _) (step_contractive ht (ha z.2) (hx z.1) (hy z.1)) hp
      rw [Real.mul_rpow (ha z.2) (abs_nonneg _), mul_comm] at h
      exact h
end ExcursionStationaryApproximation
