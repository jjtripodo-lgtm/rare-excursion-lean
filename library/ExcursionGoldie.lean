module

public import ExcursionActualGoldieTail
public import ExcursionBlackwell

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace ExcursionRenewalEquation
open ExcursionPerpetuityAtRoot

/-- Power-tail asymptotic of the actual affine perpetuity minus one.
The density is inverse tilted mean in the integrable case, zero in the
infinite positive-mean case. A zero multiplier is allowed. -/
theorem actual_iid_goldie_tail {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A ρ) (hd : ∀ n, Measure.map (A n) ρ = Measure.map (A 0) ρ)
    (hnot : ¬ (A 0 =ᵐ[ρ] fun _ => (1 : ℝ)))
    {κ : ℝ} (hk : 0 < κ) (hkI : Integrable (fun x => (A 0 x)^κ) ρ)
    (hroot : (∫ x, (A 0 x)^κ ∂ρ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂tiltedLog (actualMultiplier ρ A) κ, x ∈ AddSubgroup.zmultiples c)) :
    Tendsto (fun y => y^κ * (ρ {x | y < perpetuity A x - 1}).toReal) atTop
      (𝓝 (ExcursionBlackwell.density (tiltedLog (actualMultiplier ρ A) κ) *
        ((∫ x, ExcursionIncrement.inc κ (perpetuity A x - 1) ∂ρ)/κ))) := by
  let p := κ / 2
  have hp : 0 < p := by dsimp [p]; linarith
  have hpk : p < κ := by dsimp [p]; linarith
  let ν := actualMultiplier ρ A
  let F := tiltedLog ν κ
  have hsub := ExcursionStrictMoment.subroot (A 0) (hA 0) (hn 0) hnot hp hpk hkI hroot
  have hkL : (∫⁻ a, density κ a ∂ν) = 1 := by
    rw [actual_mass_moment A (hA 0) (hn 0) hkI, hroot, ENNReal.ofReal_one]
  have hpL : (∫⁻ a, density p a ∂ν) < 1 := by
    rw [actual_mass_moment A (hA 0) (hn 0) hsub.1, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hsub.2
  let : IsProbabilityMeasure F := tiltedLog_prob ν hkL
  have hsmall : (∫⁻ x, ENNReal.ofReal (Real.exp (-(κ-p)*x)) ∂F) < 1 := by
    rw [tiltedLog_lintegral ν hp hpk]
    exact hpL
  have hwin (b : ℝ) (hb : 0 < b) :
      Tendsto (fun z => ((actualPotential ρ A κ) (Ioc z (z+b))).toReal)
        atTop (𝓝 (b*ExcursionBlackwell.density F)) :=
    ExcursionBlackwell.window F (sub_pos.mpr hpk) hsmall hna b hb
  exact tail_minus_one ρ _ κ _ (tail_log_to_power ρ _ κ _
    (actual_iid_tail_from_windows A hA hn hi hd hnot hk hkI hroot _ hwin))

end ExcursionRenewalEquation

namespace ExcursionRenewalEquation
open ExcursionPerpetuityAtRoot

theorem power_tail_uniform {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (X : Ω → ℝ) {κ L : ℝ} (hk : 0 ≤ κ)
    (h : Tendsto (fun y => y^κ * (ρ {x | y < X x}).toReal) atTop (𝓝 L)) :
    ∃ K : ℝ, 0 < K ∧ ∀ y > 0, (ρ {x | y < X x}).toReal ≤ K / y^κ := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((tendsto_order.1 h).2 (L+1) (by linarith))
  let K := max (L+1) ((max R 1)^κ)
  have hRp : 0 < max R 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨K, (Real.rpow_pos_of_pos hRp _).trans_le (le_max_right _ _), fun y hy => ?_⟩
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hy _)).2
  rw [mul_comm]
  by_cases hRy : R ≤ y
  · exact (hR y hRy).le.trans (le_max_left _ _)
  · have hprob : (ρ {x | y < X x}).toReal ≤ 1 := by
      have hm := ENNReal.toReal_mono (measure_ne_top ρ univ)
        (measure_mono (subset_univ {x | y < X x}) : ρ {x | y < X x} ≤ ρ univ)
      simpa only [measure_univ, ENNReal.toReal_one] using hm
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hy.le _) hprob).trans
      ((Real.rpow_le_rpow hy.le ((le_of_not_ge hRy).trans (le_max_left _ _)) hk).trans
        (le_max_right _ _))

end ExcursionRenewalEquation
