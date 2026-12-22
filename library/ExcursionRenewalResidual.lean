module

public import ExcursionInhomogeneousRenewal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ExcursionRenewalEquation
theorem scaled_moment_le (μ : Measure ℝ) [IsFiniteMeasure μ] {κ p : ℝ}
    (hp : 0 < p) (hm : Integrable (fun x : ℝ => x^p) μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ x) (z : ℝ) :
    scaled μ κ z ≤ ENNReal.ofReal ((∫ x, x^p ∂μ) * Real.exp ((κ-p)*z)) := by
  have hsub : Ioi (Real.exp z) ⊆ {x : ℝ | Real.exp (p*z) ≤ x^p} := by
    intro x hx
    have ht : Real.exp z < x := hx
    have hh := (Real.rpow_lt_rpow (Real.exp_pos z).le ht hp).le
    rw [Real.rpow_def_of_pos (Real.exp_pos z), Real.log_exp, mul_comm z p] at hh
    exact hh
  have hmkv := mul_meas_ge_le_integral_of_nonneg
    (hn.mono fun x hx => Real.rpow_nonneg hx p) hm (Real.exp (p*z))
  have hb : μ.real (Ioi (Real.exp z)) ≤ (∫ x, x^p ∂μ) / Real.exp (p*z) := by
    apply (le_div_iff₀ (Real.exp_pos _)).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans hmkv
  rw [scaled,tail,← ENNReal.ofReal_toReal (measure_ne_top μ (Ioi (Real.exp z)))]
  have hmul := mul_le_mul_of_nonneg_left hb (Real.exp_pos (κ*z)).le
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (κ*z) * ((∫ x, x^p ∂μ) / Real.exp (p*z)) := hmul
    _ = _ := by rw [div_eq_mul_inv, ← Real.exp_neg, mul_left_comm, ← Real.exp_add]; congr 2; ring
theorem residual_tendsto {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (S : ℕ → Ω → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] {κ p m : ℝ}
    (hp : 0 < p) (hm : Integrable (fun x : ℝ => x^p) μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ x) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hneg : ∀ n, ∫⁻ x, ENNReal.ofReal (Real.exp (-(κ-p)*S n x)) ∂ρ =
      ENNReal.ofReal (m^n)) (z : ℝ) :
    Tendsto (fun n => ∫⁻ x, scaled μ κ (z - S n x) ∂ρ) atTop (𝓝 0) := by
  let C := (∫ x, x^p ∂μ) * Real.exp ((κ-p)*z)
  have hC : 0 ≤ C := mul_nonneg (integral_nonneg_of_ae
    (hn.mono fun _ hx => Real.rpow_nonneg hx p)) (Real.exp_pos _).le
  have hbound (n : ℕ) :
      (∫⁻ x, scaled μ κ (z - S n x) ∂ρ) ≤ ENNReal.ofReal (C*m^n) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(κ-p)*S n x)) ∂ρ := by
        apply lintegral_mono
        intro x
        have h := scaled_moment_le μ hp hm hn (z-S n x) (κ := κ)
        rw [mul_sub, sub_eq_add_neg ((κ-p)*z), Real.exp_add, ← mul_assoc, ← neg_mul] at h
        change scaled μ κ (z-S n x) ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(κ-p)*S n x))
        rwa [← ENNReal.ofReal_mul hC]
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hneg, ← ENNReal.ofReal_mul hC]
  have hz : Tendsto (fun n : ℕ => C*m^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hm0 hm1).const_mul C
  have hz' : Tendsto (fun n : ℕ => ENNReal.ofReal (C*m^n)) atTop (𝓝 0) := by
    change Tendsto (ENNReal.ofReal ∘ (fun n : ℕ => C*m^n)) atTop (𝓝 0)
    have hcont : Tendsto ENNReal.ofReal (𝓝 (0:ℝ)) (𝓝 (ENNReal.ofReal (0:ℝ))) :=
      ENNReal.continuous_ofReal.continuousAt
    rw [ENNReal.ofReal_zero] at hcont
    exact hcont.comp hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz'
    (fun _ => bot_le) hbound
end ExcursionRenewalEquation
