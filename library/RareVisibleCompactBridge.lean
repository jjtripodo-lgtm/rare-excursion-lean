module

public import RareVisibleModulus
public import RareVisibleWeakModulus

@[expose] public section

open MeasureTheory Filter
namespace RareVisibleCompactBridge
open RareHellingerProduct RareRawProductStrip RareVisibleModulus RareVisibleWeakModulus
noncomputable section

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable (N : ℕ → ℕ) (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
variable (z : ∀ n, Ω n → ℝ)

def density (n : ℕ) (x : ℝ) (ω : Fin (N n) → Ω n) : ℝ :=
  joint (fun _ w => 1+x*z n w) ω

def null (n : ℕ) : Measure (Fin (N n) → Ω n) :=
  Measure.pi (fun _ => μ n)

instance (n : ℕ) : IsProbabilityMeasure (null N μ n) := inferInstanceAs
  (IsProbabilityMeasure (Measure.pi (fun _ : Fin (N n) => μ n)))

omit [∀ n, MeasurableSpace (Ω n)] in
theorem density_positive (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hz : ∀ w, -(1/2 : ℝ) ≤ z n w) (ω : Fin (N n) → Ω n) :
    0 < density N z n x ω := by
    unfold density joint
    apply Finset.prod_pos
    intro i _
    have hh := mul_nonneg hx (show 0 ≤ z n (ω i)+1/2 by linarith [hz (ω i)])
    nlinarith

theorem density_integrable (n : ℕ) (x : ℝ) (hi : Integrable (z n) (μ n)) :
    Integrable (density N z n x) (null N μ n) :=
  joint_integrable _ _ (fun _ => (integrable_const 1).add (hi.const_mul x))

theorem density_unit (n : ℕ) (x : ℝ) (hi : Integrable (z n) (μ n))
    (hzero : ∫ ω, z n ω ∂μ n = 0) :
    (∫ ω, density N z n x ω ∂null N μ n) = 1 := by
  apply joint_unit
  intro _
  rw [integral_add (integrable_const 1) (hi.const_mul x), integral_const_mul, hzero]
  simp

theorem density_measurable (n : ℕ) (x : ℝ) (hm : Measurable (z n)) :
    Measurable (density N z n x) := by
  unfold density joint
  apply Finset.measurable_prod
  intro i _
  exact measurable_const.add (measurable_const.mul (hm.comp (measurable_pi_apply i)))

theorem visible_L1_modulus {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (g : Ξ → ℝ) (hg : Measurable g)
    (hm : ∀ n, Measurable (z n)) (hi : ∀ n, Integrable (z n) (μ n))
    (hz : ∀ n w, -(1/2 : ℝ) ≤ z n w) (hzero : ∀ n, ∫ ω, z n ω ∂μ n = 0)
    (hw : ∀ q : ℝ → ℝ, Continuous q → (∃ B : ℝ, ∀ x, |q x| ≤ B) →
      Tendsto (fun n => ∫ ω, q (Real.log (density N z n 1 ω)) ∂null N μ n) atTop
        (nhds (∫ ω, q (g ω) ∂ν))) :
    ∃ c > 0, ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      (∫ ω, |density N z n x ω - density N z n y ω| ∂null N μ n) ≤
        2*Real.sqrt (-4*Real.log c*|y-x|) := by
  have hn1 (n : ℕ) (ω : Fin (N n) → Ω n) : 0 < density N z n 1 ω :=
    density_positive N z n (by norm_num) (by norm_num) (hz n) ω
  have he (n : ℕ) (ω : Fin (N n) → Ω n) :
      Real.exp (Real.log (density N z n 1 ω)/2) = Real.sqrt (density N z n 1 ω) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hn1 n ω), div_eq_mul_inv]
    norm_num
  have ha (n : ℕ) : Integrable (fun ω => Real.exp (Real.log (density N z n 1 ω)/2)) (null N μ n) := by
    simp_rw [he]
    simpa using affinity_integrable (null N μ n) (fun _ => 1) (density N z n 1)
      (integrable_const 1) (density_integrable N μ z n 1 (hi n))
      (fun _ => zero_le_one) (fun ω => (hn1 n ω).le)
  obtain ⟨c,hc,hb⟩ := positive_affinity_lower_of_log_tests (null N μ) ν
    (fun n ω => Real.log (density N z n 1 ω)) g
    (fun n => (density_measurable N z n 1 (hm n)).log) hg ha hw
  refine ⟨c,hc,?_⟩
  filter_upwards [hb] with n hn
  intro x hx y hy
  have hcap : c ≤ affinity (null N μ n)
      (joint (fun _ : Fin (N n) => fun _ : Ω n => (1 : ℝ)))
      (joint (fun _ => fun w => 1+z n w)) := by
    simp_rw [he] at hn
    simpa [affinity, density, joint] using hn
  have hcost := visible_product_cost (μ n) (z n) (hi n) (hz n) (hzero n) (N n)
    hx.1 hx.2 hy.1 hy.2 hc hcap
  refine (likelihood_L1_le_sqrt_cost (null N μ n) _ _
    (density_integrable N μ z n x (hi n)) (density_integrable N μ z n y (hi n))
    (fun ω => (density_positive N z n hx.1 hx.2 (hz n) ω).le)
    (fun ω => (density_positive N z n hy.1 hy.2 (hz n) ω).le)
    (density_unit N μ z n x (hi n) (hzero n)) (density_unit N μ z n y (hi n) (hzero n))).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcost) (by norm_num)

/-- The limiting density modulus is inherited at the same fixed pair; no continuity
construction of a limiting process in the parameter is used. -/
theorem visible_limit_L1_modulus {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (g₀ g₁ : Ξ → ℝ)
    (mg₀ : Measurable g₀) (mg₁ : Measurable g₁)
    (ig : Integrable (fun w => |Real.exp (g₀ w)-Real.exp (g₁ w)|) ν)
    (hm : ∀ n, Measurable (z n)) (hi : ∀ n, Integrable (z n) (μ n))
    (hz : ∀ n w, -(1/2 : ℝ) ≤ z n w)
    {x y B : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ q : ℝ × ℝ → ℝ, Continuous q → (∃ C : ℝ, ∀ w, |q w| ≤ C) →
      Tendsto (fun n => ∫ w, q (Real.log (density N z n x w),Real.log (density N z n y w))
        ∂null N μ n) atTop (nhds (∫ w, q (g₀ w,g₁ w) ∂ν)))
    (hB : ∀ᶠ n in atTop, (∫ w, |density N z n x w-density N z n y w| ∂null N μ n) ≤ B) :
    (∫ w, |Real.exp (g₀ w)-Real.exp (g₁ w)| ∂ν) ≤ B := by
  have he (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (w : Fin (N n) → Ω n) :
      Real.exp (Real.log (density N z n a w)) = density N z n a w :=
    Real.exp_log (density_positive N z n ha.1 ha.2 (hz n) w)
  apply limiting_L1_bound_of_log_tests (null N μ) ν
    (fun n w => Real.log (density N z n x w)) (fun n w => Real.log (density N z n y w)) g₀ g₁
    (fun n => (density_measurable N z n x (hm n)).log)
    (fun n => (density_measurable N z n y (hm n)).log) mg₀ mg₁ _ ig hw
  · simpa only [he x hx, he y hy] using hB
  · intro n
    simp_rw [he x hx, he y hy]
    exact ((density_integrable N μ z n x (hi n)).sub (density_integrable N μ z n y (hi n))).abs

end
end RareVisibleCompactBridge
