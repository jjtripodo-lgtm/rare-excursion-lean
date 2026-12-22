module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
namespace ExcursionMovingTail

private noncomputable def normalizedTail (T : ℝ → ℝ) (κ C u : ℝ) : ℝ :=
  if 0 < u then (u⁻¹)^κ * T (u⁻¹) else C

private theorem normalizedTail_at_zero (T : ℝ → ℝ) (κ C : ℝ)
    (h : Tendsto (fun y => y^κ * T y) atTop (𝓝 C)) :
    Tendsto (normalizedTail T κ C) (𝓝 0) (𝓝 C) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 h ε hε)
  have hpos : 0 < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [Iio_mem_nhds (inv_pos.mpr hpos)] with u hu
  change u < (max 1 B)⁻¹ at hu
  by_cases hp : 0 < u
  · have hu₁ : (max 1 B) ≤ u⁻¹ := by
      have h' : u < 1 / max 1 B := by simpa only [one_div] using hu
      rw [← one_div]
      apply (le_div_iff₀ hp).2
      nlinarith [(lt_div_iff₀ hpos).1 h']
    simpa only [normalizedTail, ite_eq_left hp] using hB (u⁻¹) ((le_max_right _ _).trans hu₁)
  · simp [normalizedTail, hp, hε]

/-- Fixed finite-depth moving fractional-linear tail under regular variation.
All coefficient functions may vary along an arbitrary filter. The event
denominator only has to be positive on the support for small parameter, and
no nonzero-slope or boundary atom assumption is used. -/
theorem moving_fractional_tail {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (hX : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (L : Filter I) (t a b c d : I → ℝ) (a₀ c₀ x κ C : ℝ)
    (hx : 0 < x) (hk : 0 < κ)
    (ht : Tendsto t L (𝓝 0)) (htp : ∀ᶠ i in L, 0 < t i)
    (ha : Tendsto a L (𝓝 a₀)) (hb : Tendsto b L (𝓝 0))
    (hc : Tendsto c L (𝓝 c₀)) (hd : Tendsto d L (𝓝 1))
    (hden : ∀ᶠ i in L, ∀ᵐ ω ∂μ, 0 < c i*(t i*X ω) + d i)
    (htail : Tendsto (fun y => y^κ * (μ {ω | y < X ω}).toReal) atTop (𝓝 C)) :
    Tendsto (fun i => (t i)^(-κ) *
      (μ {ω | x < (a i*(t i*X ω)+b i)/(c i*(t i*X ω)+d i)}).toReal)
      L (𝓝 (C*x^(-κ)*(max (a₀-x*c₀) 0)^κ)) := by
  let T : ℝ → ℝ := fun y => (μ {ω | y < X ω}).toReal
  let N := fun i => x*d i-b i
  let S := fun i => a i-x*c i
  let v := fun i => max (S i) 0 / N i
  have hN : Tendsto N L (𝓝 x) := by
    simpa [N] using ((tendsto_const_nhds (x := x)).mul hd).sub hb
  have hS : Tendsto S L (𝓝 (a₀-x*c₀)) :=
    ha.sub ((tendsto_const_nhds (x := x)).mul hc)
  have hv : Tendsto v L (𝓝 (max (a₀-x*c₀) 0 / x)) :=
    (hS.max tendsto_const_nhds).div hN hx.ne'
  have hu : Tendsto (fun i => t i * v i) L (𝓝 0) := by simpa using ht.mul hv
  have hP := (normalizedTail_at_zero T κ C htail).comp hu
  have hvκ := (Real.continuousAt_rpow_const _ κ (Or.inr hk.le)).tendsto.comp hv
  have hlim : Tendsto (fun i => (v i)^κ * normalizedTail T κ C (t i*v i))
      L (𝓝 (C*x^(-κ)*(max (a₀-x*c₀) 0)^κ)) := by
    have H := hvκ.mul hP
    rw [Real.div_rpow (le_max_right _ _) hx.le] at H
    rw [Real.rpow_neg hx.le]
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using H
  refine hlim.congr' ?_
  filter_upwards [htp, hden, (tendsto_order.1 hN).1 0 hx] with i hti hdi hNi
  change 0 < N i at hNi
  have he (ω : Ω) (hω : 0 < c i*(t i*X ω) + d i) :
       x < (a i*(t i*X ω)+b i)/(c i*(t i*X ω)+d i) ↔ N i < S i*(t i*X ω) := by
    rw [lt_div_iff₀ hω]
    dsimp [N,S]
    constructor <;> intro h <;> nlinarith
  by_cases hsi : 0 < S i
  · have hvi : 0 < v i := by dsimp [v]; rw [max_eq_left hsi.le]; exact div_pos hsi hNi
    have hp : 0 < t i * v i := mul_pos hti hvi
    have hEq : μ {ω | x < (a i*(t i*X ω)+b i)/(c i*(t i*X ω)+d i)} =
        μ {ω | (t i*v i)⁻¹ < X ω} := by
      apply measure_congr
      filter_upwards [hdi] with ω hω
      rw [he ω hω, ← one_div, div_lt_iff₀ hp]
      have ha' : X ω * (t i*v i) = S i*(t i*X ω)/N i := by
        dsimp [v]
        rw [max_eq_left hsi.le]
        ring
      rw [ha', lt_div_iff₀ hNi, one_mul]
    rw [hEq, normalizedTail, ite_eq_left hp]
    change (v i)^κ * ((t i * v i)⁻¹ ^ κ * T ((t i*v i)⁻¹)) =
      (t i)^(-κ)*T ((t i*v i)⁻¹)
    rw [mul_inv_rev, Real.mul_rpow (inv_nonneg.mpr hvi.le) (inv_nonneg.mpr hti.le),
      Real.inv_rpow hvi.le, Real.inv_rpow hti.le, Real.rpow_neg hti.le]
    have hne : (v i)^κ ≠ 0 := (Real.rpow_pos_of_pos hvi _).ne'
    field_simp
  · have hv0 : v i = 0 := by dsimp [v]; rw [max_eq_right (le_of_not_gt hsi), zero_div]
    have hE : μ {ω | x < (a i*(t i*X ω)+b i)/(c i*(t i*X ω)+d i)} = 0 := by
      rw [← measure_empty (μ := μ)]
      apply measure_congr
      filter_upwards [hdi, hX] with ω hω hxω
      simp only [mem_empty_iff_false, iff_false]
      intro hw
      have h := (he ω hω).1 hw
      have hn : S i*(t i*X ω) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hsi) (mul_nonneg hti.le hxω)
      linarith
    simp [hv0, hE, Real.zero_rpow hk.ne']
/-- Uniform integrable envelope for the finite-word moving-tail limit, from
the affine domination Y ≤ t(D+QX). No small-t or Q>0 restriction. -/
theorem scaled_tail_affine_domination {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → ℝ)
    (t D Q K κ x : ℝ) (ht : 0 < t) (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hk : 0 < κ) (hx : 0 < x)
    (hle : ∀ᵐ ω ∂μ, Y ω ≤ t * (D+Q*X ω))
    (hcap : ∀ y > 0, (μ {ω | y < X ω}).toReal ≤ K*y^(-κ)) :
    t^(-κ) * (μ {ω | x < Y ω}).toReal ≤
      (2/x)^κ * (D^κ + K*Q^κ) := by
  have h₂x : 0 ≤ 2/x := (div_pos (by norm_num) hx).le
  have hq : 0 ≤ (2/x)^κ * (K*Q^κ) :=
    mul_nonneg (Real.rpow_nonneg h₂x _) (mul_nonneg hK (Real.rpow_nonneg hQ _))
  have hd : 0 ≤ (2/x)^κ * D^κ := mul_nonneg (Real.rpow_nonneg h₂x _) (Real.rpow_nonneg hD _)
  by_cases hbig : x/2 < t*D
  · have hP : (μ {ω | x < Y ω}).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono (measure_ne_top μ univ)
        (show μ {ω | x < Y ω} ≤ μ univ from measure_mono (subset_univ _))
    have hh : t⁻¹ ≤ (2/x)*D := by
      rw [← one_div, div_le_iff₀ ht, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hx]
      nlinarith
    have hpow := Real.rpow_le_rpow (inv_nonneg.mpr ht.le) hh hk.le
    rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, Real.mul_rpow h₂x hD] at hpow
    have H := mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg ht.le (-κ))
    rw [mul_one] at H
    rw [mul_add]
    linarith
  · have hsmall : t*D ≤ x/2 := le_of_not_gt hbig
    rcases eq_or_lt_of_le hQ with hQ0 | hQp
    · have hE : μ {ω | x < Y ω} = 0 := by
        rw [← measure_empty (μ := μ)]
        apply measure_congr
        filter_upwards [hle] with ω hw
        simp only [← hQ0, zero_mul, add_zero] at hw
        simp only [mem_empty_iff_false, iff_false]
        intro hY
        change x < Y ω at hY
        linarith
      rw [hE, ENNReal.toReal_zero, mul_zero, mul_add]
      linarith
    · let y := x / (2*t*Q)
      have hy : 0 < y := div_pos hx (mul_pos (mul_pos (by norm_num) ht) hQp)
      have hsub : {ω | x < Y ω} ≤ᵐ[μ] {ω | y < X ω} := by
        filter_upwards [hle] with ω hw hY
        change x < Y ω at hY
        have hh : x < (2*t*Q)*X ω := by nlinarith
        exact (div_lt_iff₀ (mul_pos (mul_pos (by norm_num) ht) hQp)).2 (by nlinarith)
      have hbound := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
      have H := mul_le_mul_of_nonneg_left (hbound.trans (hcap y hy)) (Real.rpow_nonneg ht.le (-κ))
      have hprod : t^(-κ) * (K * y^(-κ)) = (2/x)^κ * (K*Q^κ) := by
        have hAlg : (t*y)⁻¹ = (2/x)*Q := by
          dsimp [y]
          field_simp
        rw [show t^(-κ) * (K*y^(-κ)) = K*(t^(-κ)*y^(-κ)) by ring, ← Real.mul_rpow ht.le hy.le,
          Real.rpow_neg (mul_nonneg ht.le hy.le), ← Real.inv_rpow (mul_nonneg ht.le hy.le),
          hAlg, Real.mul_rpow h₂x hQ]
        ring
      rw [hprod] at H
      rw [mul_add]
      linarith
end ExcursionMovingTail
