module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import RareBlockCentered
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace RareHeavyDerivativeEnvelope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem weighted {g d : ℝ → E} {C k : ℝ} (mg : Measurable g)
    (h0 : g 0 = 0) (_hC : 0 ≤ C) (hk1 : 1 < k) (hk2 : k < 2)
    (hd : ∀ x ≥ 0, HasDerivAt g (d x) x)
    (h₁ : ∀ x ≥ 0, ‖g x‖ ≤ C) (h₂ : ∀ x ≥ 0, ‖d x‖ ≤ C) :
    IntegrableOn (fun x : ℝ => ‖g x‖ * x^(-k)) (Ioi 0) := by
  have hloc : IntegrableOn (fun x : ℝ => ‖g x‖ * x^(-k)) (Ioc 0 1) := by
    have hpow : IntegrableOn (fun x : ℝ => x^(1-k)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < (1:ℝ)-k)).1
    apply (hpow.const_mul C).mono' (mg.norm.mul (measurable_id.pow_const _)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with x hx
    have hnx : 0 ≤ x^(-k) := Real.rpow_nonneg hx.1.le _
    dsimp only [Pi.mul_apply,id_eq]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hnx)]
    have hb : ‖g x - g 0‖ ≤ C*‖x-0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Ici 0) (f := g) (f' := d)
        (fun y hy => (hd y hy).hasDerivWithinAt)
        (fun y hy => h₂ y hy) (convex_Ici 0) (show (0:ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 from hx.1.le)
    rw [h0,sub_zero,sub_zero,Real.norm_of_nonneg hx.1.le] at hb
    calc
      _ ≤ (C*x)*x^(-k) := mul_le_mul_of_nonneg_right hb hnx
      _ = C*x^(1-k) := by
        rw [mul_assoc, show x * x^(-k) = x^(1-k) by
          calc
            x * x^(-k) = x^(1:ℝ) * x^(-k) := by rw [Real.rpow_one]
            _ = _ := (Real.rpow_add hx.1 1 (-k)).symm]
  have htail : IntegrableOn (fun x : ℝ => ‖g x‖ * x^(-k)) (Ioi 1) := by
    have hpow := integrableOn_Ioi_rpow_of_lt (by linarith : -k < -1) zero_lt_one
    apply (hpow.const_mul C).mono' (mg.norm.mul (measurable_id.pow_const _)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with x hx
    have hnx : 0 ≤ x^(-k) := Real.rpow_nonneg (zero_le_one.trans (show 1 < x from hx).le) _
    dsimp only [Pi.mul_apply,id_eq]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hnx)]
    exact mul_le_mul_of_nonneg_right (h₁ x (zero_le_one.trans (show 1 < x from hx).le)) hnx
  have hu : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext x; simp only [mem_union,mem_Ioc,mem_Ioi]; constructor
    · rintro (⟨h,_⟩|h); exact h; linarith
    · intro h; rcases le_or_gt x 1 with hx | hx
      · exact Or.inl ⟨h,hx⟩
      · exact Or.inr hx
  rw [← hu]
  exact hloc.union htail

end RareHeavyDerivativeEnvelope
end
