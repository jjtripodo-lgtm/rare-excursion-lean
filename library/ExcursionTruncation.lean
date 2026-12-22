module

public import ExcursionForcingBound

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace ExcursionTruncation

theorem two_sided {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (U : Ω → ℝ) (hU : Measurable U)
    {κ V s r d M : ℝ} (hr : 0 < r) (hrκ : r < κ) (hκs : κ < s)
    (hV : 0 ≤ V) (hd : 0 < d) (hM : 0 < M) (hn : ∀ᵐ x ∂ρ, 0 ≤ U x)
    (htail : ∀ x > 0, ρ {ω | x < U ω} ≤ ENNReal.ofReal (V*x^(-κ))) :
    let low := fun x => if U x ≤ d then U x^s else 0
    let high := fun x => if M < U x then U x^r else 0
    (Integrable low ρ ∧ (∫ x, low x ∂ρ) ≤ (V*s/(s-κ))*d^(s-κ)) ∧
    (Integrable high ρ ∧ (∫ x, high x ∂ρ) ≤ (V*κ/(κ-r))*M^(r-κ)) := by
  classical
  dsimp only
  have hκ : 0 < κ := hr.trans hrκ
  have hs : 0 < s := hκ.trans hκs
  have hsκ : 0 < s-κ := sub_pos.mpr hκs
  have standardized (e : ℝ) (he : 0 < e) :
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, 0 ≤ x) ∧
        (∀ x > 0, ν (Ioi x) ≤ ENNReal.ofReal ((V*e^(-κ))*x^(-κ))) ∧
        (∀ (g : ℝ → ℝ≥0∞), Measurable g → (∫⁻ x, g (U x/e) ∂ρ) = ∫⁻ x, g x ∂ν) := by
    let W : Ω → ℝ := fun x => U x/e
    have mW : Measurable W := hU.div_const _
    let ν := Measure.map W ρ
    have hν : IsProbabilityMeasure ν := by
      constructor
      rw [Measure.map_apply mW MeasurableSet.univ, preimage_univ,measure_univ]
    have nν : ∀ᵐ x ∂ν, 0 ≤ x := (ae_map_iff mW.aemeasurable measurableSet_Ici).2
      (hn.mono fun _ hx => div_nonneg hx he.le)
    refine ⟨ν,hν,nν,?_,?_⟩
    · intro x hx
      rw [Measure.map_apply mW measurableSet_Ioi]
      have heq : W ⁻¹' Ioi x = {ω | x*e < U ω} := by
        ext ω
        exact lt_div_iff₀ he
      rw [heq]
      rw [mul_comm (V*e^(-κ)), ← mul_assoc, mul_comm (x^(-κ)) V, mul_assoc, ← Real.mul_rpow hx.le he.le]
      exact htail (x*e) (mul_pos hx he)
    · intro g hg
      exact (lintegral_map hg mW).symm
  have finish {g : Ω → ℝ} (mg : Measurable g) (ng : ∀ᵐ x ∂ρ, 0 ≤ g x)
      {B : ℝ} (hB : 0 ≤ B) (h : (∫⁻ x, ENNReal.ofReal (g x) ∂ρ) ≤ ENNReal.ofReal B) :
      Integrable g ρ ∧ (∫ x, g x ∂ρ) ≤ B := by
    refine ⟨⟨mg.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal ng).2
      (h.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae ng mg.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hB)
  constructor
  · obtain ⟨ν,hprob,hν,hbound,hmap⟩ := standardized d hd
    let :=  hprob
    let g : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal ((min y 1)^s)
    have mg : Measurable g := ((measurable_id.min measurable_const).pow_const _).ennreal_ofReal
    have hv : 0 ≤ V*d^(-κ) := by positivity
    let low := fun x => if U x ≤ d then U x^s else 0
    have ml : Measurable low := (hU.pow_const _).ite (measurableSet_le hU measurable_const) measurable_const
    have nl : ∀ᵐ x ∂ρ, 0 ≤ low x := hn.mono fun x hx => by
      dsimp only [low]
      split_ifs
      · exact Real.rpow_nonneg hx _
      · exact le_rfl
    refine finish ml nl (by positivity) ?_
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (d^s)*g (U x/d) ∂ρ := by
        apply lintegral_mono_ae
        filter_upwards [hn] with x hx
        dsimp only [low,g]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
        apply ENNReal.ofReal_le_ofReal
        by_cases h : U x ≤ d
        · rw [ite_eq_left h,min_eq_left ((div_le_iff₀ hd).2 (by simpa using h)),
            Real.div_rpow hx hd.le]
          have hD : d^s ≠ 0 := (Real.rpow_pos_of_pos hd _).ne'
          field_simp
          exact le_rfl
        · rw [ite_eq_right h]
          exact mul_nonneg (Real.rpow_nonneg hd.le _)
            (Real.rpow_nonneg (le_min (div_nonneg hx hd.le) zero_le_one) _)
      _ = ENNReal.ofReal (d^s) * (∫⁻ x, g x ∂ν) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hmap g mg]
      _ ≤ ENNReal.ofReal (d^s) * ENNReal.ofReal ((V*d^(-κ))*s/(s-κ)) :=
        mul_le_mul_right (ExcursionForcingBound.cap_bound ν hν hκ hκs hv hbound) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
        congr 1
        rw [show d^s * ((V*d^(-κ))*s/(s-κ)) = (V*s/(s-κ))*(d^s*d^(-κ)) by ring,
          ← Real.rpow_add hd]
        rfl
  · obtain ⟨ν,inst,hν,hbound,hmap⟩ := standardized M hM
    let :=  inst
    let g : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal ((if 1 < y then y else 0)^r)
    have mg : Measurable g :=
      ((measurable_id.ite measurableSet_Ioi measurable_const).pow_const _).ennreal_ofReal
    have hv : 0 ≤ V*M^(-κ) := by positivity
    let high := fun x => if M < U x then U x^r else 0
    have mh : Measurable high := (hU.pow_const _).ite (measurableSet_lt measurable_const hU) measurable_const
    have nh : ∀ᵐ x ∂ρ, 0 ≤ high x := hn.mono fun x hx => by
      dsimp only [high]
      split_ifs
      · exact Real.rpow_nonneg hx _
      · exact le_rfl
    have hdiv : 0 < κ-r := sub_pos.mpr hrκ
    refine finish mh nh (by positivity) ?_
    calc
      _ = ∫⁻ x, ENNReal.ofReal (M^r)*g (U x/M) ∂ρ := by
        apply lintegral_congr_ae
        filter_upwards [hn] with x hx
        dsimp only [high,g]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)]
        congr 1
        have he : 1 < U x / M ↔ M < U x := by rw [lt_div_iff₀ hM,one_mul]
        by_cases h : M < U x
        · rw [ite_eq_left h, ite_eq_left (he.mpr h), Real.div_rpow hx hM.le]
          have hD : M^r ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
          field_simp
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (he.mp h')),
            Real.zero_rpow hr.ne',mul_zero]
      _ = ENNReal.ofReal (M^r) * (∫⁻ x, g x ∂ν) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hmap g mg]
      _ ≤ ENNReal.ofReal (M^r) * ENNReal.ofReal ((V*M^(-κ))*(1+r/(κ-r))) :=
        mul_le_mul_right (ExcursionForcingBound.high_bound ν hr hrκ hv hbound) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)]
        congr 1
        rw [show M^r * ((V*M^(-κ))*(1+r/(κ-r))) =
          (V*κ/(κ-r))*(M^r*M^(-κ)) by field_simp; ring, ← Real.rpow_add hM]
        rfl

end ExcursionTruncation
