module

public import RareStripHellinger
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace RareCriticalStripCap
open ExcursionForcingBound RareStripHellinger
noncomputable section

/-- At the critical exponent the capped second moment has exactly one
logarithmic loss, rather than the divergent heavy-tail denominator. -/
theorem cap_integral (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {u K : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1) (hK : 0 ≤ K) (hn : ∀ᵐ x ∂ρ, 0 ≤ x)
    (hTail : ∀ r > 0, ρ (Ioi r) ≤ ENNReal.ofReal (K*r^(-(2:ℝ)))) :
    (∫⁻ x, ENNReal.ofReal ((min x 1)^2) ∂ρ) ≤
      ENNReal.ofReal (u^2+2*K*Real.log u⁻¹) := by
  let Y : ℝ → ℝ := fun x => min x 1
  have mY : Measurable Y := measurable_id.min measurable_const
  have hY : ∀ᵐ x ∂ρ, 0 ≤ Y x := hn.mono fun _ hx => le_min hx zero_le_one
  let f (r : ℝ) := ρ {x | r < Y x} * ENNReal.ofReal (r^((2:ℝ)-1))
  have hf (r : ℝ) : {x | r < Y x} ⊆ Ioi r := fun _ hr =>
    (lt_min_iff.mp (show r < min _ 1 from hr)).1
  have hrep : (∫⁻ x, ENNReal.ofReal ((min x 1)^2) ∂ρ) =
      ENNReal.ofReal 2 * ∫⁻ r in Ioi (0:ℝ), f r := by
    simpa only [Y, f, Real.rpow_two] using
      power_layercake ρ Y mY hY (q := (2:ℝ)) (by norm_num)
  have h₁ : (∫⁻ r in Ioc (0:ℝ) u, f r) ≤ ENNReal.ofReal (u^2/2) := by
    calc
      _ ≤ ∫⁻ r in Ioc (0:ℝ) u, ENNReal.ofReal (r^((2:ℝ)-1)) := by
        apply lintegral_mono
        intro r
        calc
          _ ≤ ρ univ * ENNReal.ofReal (r^((2:ℝ)-1)) :=
            mul_le_mul_left (measure_mono (subset_univ _)) _
          _ = _ := by rw [measure_univ,one_mul]
      _ = _ := by
        rw [power_interval (q := (2:ℝ)) (by norm_num) le_rfl hu.le]
        simp only [Real.rpow_two,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero]
  have hzero : (0:ℝ) ∉ uIcc u 1 := by
    rw [uIcc_of_le hu1]
    exact fun h => (not_le_of_gt hu) h.1
  have hLog : 0 ≤ Real.log u⁻¹ := Real.log_nonneg ((one_le_inv₀ hu).2 hu1)
  have hLogInt : (∫⁻ r in Ioc u 1, ENNReal.ofReal r⁻¹) = ENNReal.ofReal (Real.log u⁻¹) := by
    have hi : IntervalIntegrable (fun r : ℝ => r⁻¹) volume u 1 :=
      intervalIntegrable_inv_iff.2 (Or.inr hzero)
    rw [← ofReal_integral_eq_lintegral_ofReal hi.1,
      ← intervalIntegral.integral_of_le hu1,integral_inv hzero,one_div]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact inv_nonneg.mpr (hu.trans hx.1).le
  have h₂ : (∫⁻ r in Ioc u 1, f r) ≤ ENNReal.ofReal (K*Real.log u⁻¹) := by
    calc
      _ ≤ ∫⁻ r in Ioc u 1, ENNReal.ofReal K * ENNReal.ofReal r⁻¹ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have h' := (mul_le_mul_left (measure_mono (hf r)) (ENNReal.ofReal (r^((2:ℝ)-1)))).trans
          (weighted_tail (hu.trans hr.1) (q := (2:ℝ)) hK (hTail r (hu.trans hr.1)))
        unfold f
        norm_num at h' ⊢
        simpa only [Real.rpow_neg_one,f] using h'
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hLogInt,← ENNReal.ofReal_mul hK]
  have h₃ : (∫⁻ r in Ioi (1:ℝ), f r) = 0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have he : {x | r < Y x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => not_lt_of_ge hr.le
        (lt_min_iff.mp (show r < min x 1 from hx)).2
    simp [f,he]
  have hsplit : (∫⁻ r in Ioc (0:ℝ) 1, f r) =
      (∫⁻ r in Ioc (0:ℝ) u, f r) + (∫⁻ r in Ioc u 1, f r) := by
    have he : Ioc (0:ℝ) u ∪ Ioc u 1 = Ioc (0:ℝ) 1 := by
      ext x
      constructor
      · rintro (h|h)
        · exact ⟨h.1,h.2.trans hu1⟩
        · exact ⟨hu.trans h.1,h.2⟩
      · intro h
        rcases le_or_gt x u with hu'|hu'
        · exact Or.inl ⟨h.1,hu'⟩
        · exact Or.inr ⟨hu',h.2⟩
    have hDis : Disjoint (Ioc (0:ℝ) u) (Ioc u 1) :=
      disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy.1
    rw [← he,lintegral_union measurableSet_Ioc hDis]
  rw [hrep,split_Ioi _ zero_le_one,hsplit,h₃,add_zero]
  apply (mul_le_mul_right (add_le_add h₁ h₂) _).trans
  rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hK hLog),← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

theorem critical_strip_integral (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {u K : ℝ} (hu0 : 0 < u) (hu : u ≤ 1/2)
    (hK : 0 ≤ K)
    (hpos : ∀ᵐ x ∂ρ, 0 ≤ x)
    (h : ∀ r > 0, ρ (Ioi r) ≤ ENNReal.ofReal (K*r^(-(2:ℝ)))) :
    (∫⁻ x, ENNReal.ofReal (sqH (1+x-u) 1) ∂ρ) ≤
    ENNReal.ofReal (4*(u^2 + (u^2+2*K*Real.log u⁻¹) + K*(1+1/((2:ℝ)-1)))) := by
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
  have hcap := cap_integral ρ hu0 (by linarith : u ≤ 1) hK hpos h
  have hhigh := ExcursionForcingBound.high_bound ρ (by norm_num : (0:ℝ) < 1)
      (by norm_num : (1:ℝ) < 2) hK h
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
    _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (u^2) + ENNReal.ofReal (u^2+2*K*Real.log u⁻¹) +
        ENNReal.ofReal (K*(1+1/((2:ℝ)-1)))) := by
      exact mul_le_mul' le_rfl (add_le_add (add_le_add le_rfl hcap) hhigh)
    _ = _ := by
      have hlog : 0 ≤ Real.log u⁻¹ := Real.log_nonneg ((one_le_inv₀ hu0).2 (by linarith))
      rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  

end
end RareCriticalStripCap
