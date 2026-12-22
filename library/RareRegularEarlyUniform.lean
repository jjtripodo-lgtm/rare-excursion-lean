module

public import RareRegularTransport

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace RareRegularDeletion
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

private theorem feature_bounds {a z t G : ℝ} (ha : 0≤a) (hz : 0≤z) (ht : 0≤t) (htG : t≤G) :
    |a*(z*t+(z-1))| + |a*z*t| ≤ a*((2*G+1)*(1+z)) ∧
      |a*(z*t+(z-1))-a*z*t| ≤ a*(1+z) := by
  have hz1 : |z-1|≤1+z := by
    apply abs_le.mpr
    constructor <;> linarith
  have hzt : 0≤z*t := mul_nonneg hz ht
  constructor
  · rw [abs_mul,abs_of_nonneg ha,show a*z*t=a*(z*t) by ring,abs_mul,abs_of_nonneg ha,abs_of_nonneg hzt]
    have h : |z*t+(z-1)|≤z*t+(1+z) := (abs_add_le (z*t) (z-1)).trans (by
      rw [abs_of_nonneg hzt]
      exact add_le_add_right hz1 _)
    have hh := mul_le_mul_of_nonneg_left htG hz
    have hG := ht.trans htG
    calc
      _ ≤ a*(z*t+(1+z))+a*(z*t) := add_le_add_left (mul_le_mul_of_nonneg_left h ha) _
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_left
          (show z*t+(1+z)+z*t ≤ (2*G+1)*(1+z) by nlinarith) ha
        linarith only [H]
  · rw [show a*(z*t+(z-1))-a*z*t=a*(z-1) by ring,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left hz1 ha



theorem uniform_centered_word
    (μ : Measure Ω) (ν : Measure Γ)
    (Z : Ω → ℝ) (hz : ∀ᵐ w ∂μ, 0≤Z w)
    (hIZ : Integrable (fun w => (1+Z w)^2) μ)
    (G : Γ → ℝ) (hG : ∀ v, 0≤G v) (hIG : Integrable (fun v => (2*G v+1)) ν)
    (T b : Γ → ℝ) (hT : ∀ v, 0≤T v ∧ T v≤G v)
    {ell C a : ℝ} (ha : 0<a) (hC : 0≤C)
    (hfloor : ∀ v, ell≤b v-a)
    (g d e : ℝ → ℂ)
    (hd : ∀ x≥ell, HasDerivAt g (d x) x) (he : ∀ x≥ell, HasDerivAt d (e x) x)
    (hb₂ : ∀ x≥ell, ‖e x‖≤C) :
    ‖∫ v, (a^2)⁻¹ • (∫ w, centered g d (b v)
      (a*(Z w*T v+(Z w-1))) (a*Z w*T v) ∂μ) ∂ν‖ ≤
       (∫ w, (1+Z w)^2 ∂μ)*(∫ v, C*(2*G v+1) ∂ν) := by
  refine RareHeavyEarly.norm_prod_bound μ ν (inv_nonneg.mpr (sq_nonneg a))
    (fun v => C*(2*G v+1)) (fun v => by have := hG v; positivity)
    (hIG.const_mul _) (fun w => a^2*(1+Z w)^2) (hIZ.const_mul _) ?_ _ ?_
  · rw [integral_const_mul,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ha.ne'),one_mul]
  · intro v
    filter_upwards [hz] with w hw
    let s := a*(Z w*T v+(Z w-1))
    let t := a*Z w*T v
    have hbt : 0≤t := by dsimp [t]; have := (hT v).1; positivity
    have hbs : -a≤s := by
      have H := mul_nonneg ha.le (add_nonneg (mul_nonneg hw (hT v).1) hw)
      dsimp [s]; linarith
    have hb' : ell≤b v := by linarith [hfloor v]
    have H := centered_bound (s := s) (t := t) hC hb' (by linarith [hfloor v]) (by linarith)
      hd he hb₂
    have Hb := feature_bounds ha.le hw (hT v).1 (hT v).2
    calc
      _ ≤ (C*(|s| +|t|))*|s-t| := H
      _ ≤ (C*(a*((2*G v+1)*(1+Z w))))*(a*(1+Z w)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left Hb.1 hC) Hb.2
          (abs_nonneg _) (by have := hG v; positivity)
      _ = _ := by ring

end RareRegularDeletion
end
