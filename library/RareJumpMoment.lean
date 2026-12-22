module

public import RarePoissonIntensity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareJumpMoment

theorem integrable_of_two_power_bounds {k R p C D : ℝ} (hk : k < 2) (hp : p < k)
    (hR : 0 ≤ R) (f : ℝ → ℝ) (mf : Measurable f)
    (hl : ∀ x ∈ Ioc (0:ℝ) 1, |f x| ≤ C*x^2)
    (hu : ∀ x ∈ Ioi (1:ℝ), |f x| ≤ D*x^p) :
    Integrable f (RarePoissonIntensity.intensity k R) := by
  unfold RarePoissonIntensity.intensity
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (R*x^(-1-k)))) (by simp)]
  change IntegrableOn (fun x : ℝ => (ENNReal.ofReal (R*x^(-1-k))).toReal * f x) (Ioi 0)
  have hsplit : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext x
    constructor
    · intro hx
      rcases le_or_gt x 1 with h | h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact h.1
      · exact (show (0:ℝ) < 1 from zero_lt_one).trans (show (1:ℝ) < x from h)
  rw [hsplit]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun x : ℝ => (R*C)*x^(1-k)) (Ioc 0 1) := by
      apply Integrable.const_mul
      rw [← IntegrableOn, integrableOn_Ioc_iff_integrableOn_Ioo]
      apply (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2
      · linarith
    apply hi.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal (by positivity)]
    calc
      _ ≤ (R*x^(-1-k))*(C*x^2) := mul_le_mul_of_nonneg_left (hl x hx) (by positivity)
      _ = _ := by
        rw [show 1-k = (-1-k)+2 by ring, Real.rpow_add hx0, Real.rpow_two]; ring
  · have hi : IntegrableOn (fun x : ℝ => (R*D)*x^(p-1-k)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : p-1-k < -1) zero_lt_one).const_mul _
    apply hi.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal (by positivity)]
    calc
      _ ≤ (R*x^(-1-k))*(D*x^p) := mul_le_mul_of_nonneg_left (hu x hx) (by positivity)
      _ = _ := by rw [show p-1-k = (-1-k)+p by ring, Real.rpow_add hx0]; ring


theorem log_sq_integrable {k R h : ℝ} (hk1 : 1 < k) (hk2 : k < 2)
    (hR : 0 ≤ R) (hh : 0 ≤ h) :
    Integrable (fun x : ℝ => Real.log (1+h*x)^2) (RarePoissonIntensity.intensity k R) := by
  apply integrable_of_two_power_bounds (p := 1) (C := h^2) (D := 4*h) hk2 hk1 hR _ (by fun_prop)
  · intro x hx
    have hx0 : 0 < x := hx.1
    have hz : 0 ≤ h*x := by positivity
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1+h*x by linarith)
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [Real.log_nonneg (show 1 ≤ 1+h*x by linarith),
      mul_nonneg (show 0 ≤ h*x-Real.log (1+h*x) by linarith)
        (show 0 ≤ h*x+Real.log (1+h*x) by exact add_nonneg hz (Real.log_nonneg (by linarith)))]
  · intro x hx
    have hx0 : 0 < x := zero_lt_one.trans (show 1 < x from hx)
    let y := Real.sqrt (1+h*x)
    have hy2 : y^2 = 1+h*x := Real.sq_sqrt (by positivity)
    have hy : 1 ≤ y := Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hh hx0.le])
    have hl := Real.log_le_sub_one_of_pos (show 0 < y by linarith)
    have hl0 : 0 ≤ Real.log y := Real.log_nonneg hy
    have he : Real.log (1+h*x) = 2*Real.log y := by rw [← hy2, Real.log_pow]; norm_num
    rw [abs_of_nonneg (sq_nonneg _), Real.rpow_one, he]
    nlinarith [mul_nonneg (show 0 ≤ y-1-Real.log y by linarith)
      (show 0 ≤ y-1+Real.log y by linarith)]


private theorem rpow_step (p t : ℝ) (ht : 0 < t) :
    ∃ x ∈ Ioo (1:ℝ) (1+t), (1+t)^p-1 = (p*x^(p-1))*t := by
  have hd (x : ℝ) (hx : 1 ≤ x) : DifferentiableAt ℝ (fun x : ℝ => x^p) x :=
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl (by linarith : x ≠ 0))).differentiableAt
  obtain ⟨x,hx,h⟩ := exists_deriv_eq_slope (fun x : ℝ => x^p) (show 1 < 1+t by linarith)
    (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hd x hx.1.le).differentiableWithinAt)
  rw [Real.deriv_rpow_const, Real.one_rpow, show 1+t-1=t by ring] at h
  exact ⟨x,hx,((eq_div_iff ht.ne').mp h).symm⟩

private theorem rpow_rem_bounds {p t : ℝ} (hp : 1 < p) (hp2 : p < 2) (ht : 0 ≤ t) :
    0 ≤ (1+t)^p-1-p*t ∧ (1+t)^p-1-p*t ≤ (p*(p-1))*t^2 := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp
  obtain ⟨x,hx,hxv⟩ := rpow_step p t h
  obtain ⟨y,hy,hyv⟩ := rpow_step (p-1) (x-1) (sub_pos.mpr hx.1)
  have hy' : 1 ≤ y := hy.1.le
  have hpow₁ : 1 ≤ x^(p-1) := Real.one_le_rpow hx.1.le (by linarith)
  have hpow₂ : y^((p-1)-1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy' (by linarith)
  have hv : x^(p-1)-1 ≤ (p-1)*t := by
    rw [show 1+(x-1)=x by ring] at hyv
    calc
      _ = ((p-1)*y^((p-1)-1))*(x-1) := hyv
      _ ≤ (p-1)*(x-1) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow₂ (by linarith : 0 ≤ p-1)) (sub_nonneg.mpr hx.1.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by linarith)
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ p*t by positivity) (sub_nonneg.mpr hpow₁)]
  · nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ p*t by positivity)]

theorem power_compensation_integrable {k R h p : ℝ} (hp1 : 1 < p) (hpk : p < k)
    (hk2 : k < 2) (hR : 0 ≤ R) (hh : 0 ≤ h) :
    Integrable (fun x : ℝ => (1+h*x)^p-1-p*h*x) (RarePoissonIntensity.intensity k R) := by
  have hp2 := hpk.trans hk2
  apply integrable_of_two_power_bounds (p := p) (C := p*(p-1)*h^2) (D := (1+h)^p)
    hk2 hpk hR _ (by fun_prop)
  · intro x hx
    have hx0 : 0 < x := hx.1
    obtain ⟨hn,hb⟩ := rpow_rem_bounds hp1 hp2 (show 0 ≤ h*x by positivity)
    rw [show p*h*x=p*(h*x) by ring, abs_of_nonneg hn]
    exact hb.trans_eq (by ring)
  · intro x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    obtain ⟨hn,_⟩ := rpow_rem_bounds hp1 hp2 (show 0 ≤ h*x by positivity)
    rw [show p*h*x=p*(h*x) by ring, abs_of_nonneg hn, ← Real.mul_rpow (by positivity) hx0.le]
    refine (show (1+h*x)^p-1-p*(h*x) ≤ (1+h*x)^p by nlinarith [show 0 ≤ p*(h*x) by positivity]).trans ?_
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)


theorem cutoff_power_compensation_bound {k R h p : ℝ} (hp1 : 1 < p) (hpk : p < k)
    (hk2 : k < 2) (hR : 0 ≤ R) (hh : 0 ≤ h) (a : ℝ) :
    Real.exp (∫ x in Ioi a, ((1+h*x)^p-1-p*h*x) ∂RarePoissonIntensity.intensity k R) ≤
    Real.exp (∫ x, ((1+h*x)^p-1-p*h*x) ∂RarePoissonIntensity.intensity k R) := by
  apply Real.exp_le_exp.mpr
  apply setIntegral_le_integral (power_compensation_integrable hp1 hpk hk2 hR hh)
  have hzero := RarePoissonIntensity.intensity_no_nonpositive k R
  have ha : ∀ᵐ x ∂RarePoissonIntensity.intensity k R, ¬ x ∈ Iic (0:ℝ) := by
    apply ae_iff.mpr
    have he : {x : ℝ | ¬ ¬ x ∈ Iic (0:ℝ)} = Iic (0:ℝ) :=
      Set.ext fun x => not_not
    rw [he]
    exact hzero
  filter_upwards [ha]
    with x hx
  have hx' : 0 < x := lt_of_not_ge hx
  rw [show p*h*x=p*(h*x) by ring]
  exact (rpow_rem_bounds hp1 (hpk.trans hk2) (mul_nonneg hh hx'.le)).1

end RareJumpMoment
