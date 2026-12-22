module

public import ExcursionBetaIntegrable

@[expose] public section

open Set MeasureTheory
namespace ExcursionBetaPrimeExample

noncomputable def kernel (u v x : ℝ) := x^(u-1)*(1+x)^(-(u+v))

theorem chart_kernel (u v : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (1/(1-t)^2) * kernel u v (ExcursionBetaChart.toHalfline t) =
      t^(u-1)*(1-t)^(v-1) := by
  have hv : 0 < 1-t := sub_pos.mpr ht.2
  have hd : 1 + ExcursionBetaChart.toHalfline t = 1/(1-t) := by
    unfold ExcursionBetaChart.toHalfline
    field_simp [hv.ne']; ring
  unfold kernel
  rw [hd, ExcursionBetaChart.toHalfline, Real.div_rpow ht.1.le hv.le,
    show 1/(1-t) = (1-t)⁻¹ by exact one_div _, Real.inv_rpow hv.le, ← Real.rpow_neg hv.le, neg_neg]
  have e1 : 1/(1-t)^2 = (1-t)^(-2:ℝ) := by
    rw [Real.rpow_neg hv.le,Real.rpow_two,one_div]
  rw [e1,div_eq_mul_inv, ← Real.rpow_neg hv.le]
  calc
    _ = t^(u-1)*((1-t)^(-2:ℝ)*(1-t)^(-(u-1))*(1-t)^(u+v)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hv,← Real.rpow_add hv]
      congr 2
      ring

private theorem cast_chart (u v : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ((t^(u-1)*(1-t)^(v-1) : ℝ) : ℂ) =
      (t:ℂ)^((u:ℂ)-1) * (1-(t:ℂ))^((v:ℂ)-1) := by
  rw [Complex.ofReal_mul,Complex.ofReal_cpow ht.1.le,
    Complex.ofReal_cpow (sub_pos.mpr ht.2).le]
  push_cast
  rfl

theorem halfline_beta {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (kernel u v) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), kernel u v x) = Real.Gamma u*Real.Gamma v/Real.Gamma (u+v) := by
  have hu' : 0 < (u:ℂ).re := by simpa using hu
  have hv' : 0 < (v:ℂ).re := by simpa using hv
  refine ⟨?_,?_⟩
  · have hC := Complex.betaIntegral_convergent hu' hv'
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hC
    have hRe := Complex.reCLM.integrable_comp hC
    rw [← ExcursionBetaChart.chart_image]
    apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun t ht => (ExcursionBetaChart.chart_deriv ht).hasDerivWithinAt)
      ExcursionBetaChart.chart_inj _).mpr
    apply hRe.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change (((t:ℂ)^((u:ℂ)-1) * (1-(t:ℂ))^((v:ℂ)-1))).re =
      |((1/(1-t)^2) : ℝ)| • kernel u v (ExcursionBetaChart.toHalfline t)
    rw [← cast_chart u v ht,Complex.ofReal_re,
      abs_of_nonneg (div_nonneg zero_le_one (sq_nonneg (1-t))),smul_eq_mul,chart_kernel u v ht]
  · apply Complex.ofReal_injective
    rw [ExcursionBetaChart.halfline_substitution,← integral_complex_ofReal]
    calc
      _ = Complex.betaIntegral (u:ℂ) (v:ℂ) := by
        rw [Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        change (((1/(1-t)^2) * kernel u v (ExcursionBetaChart.toHalfline t) : ℝ) : ℂ) = _
        rw [chart_kernel u v ht,cast_chart u v ht]
      _ = _ := by
        rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hu' hv']
        push_cast [← Complex.Gamma_ofReal]
        rfl

theorem beta_prime_moment_ratio {b k s : ℝ} (hb : 0 < b) (hk : 0 < k)
    (hs₁ : -b < s) (hs₂ : s < b+k) :
    (∫ a in Ioi (0:ℝ), a^s * kernel b (b+k) a) /
      (∫ a in Ioi (0:ℝ), kernel b (b+k) a) =
    Real.Gamma (b+s) * Real.Gamma (b+k-s) / (Real.Gamma b * Real.Gamma (b+k)) := by
  have hs₁' : 0 < b+s := by linarith
  have hs₂' : 0 < b+k-s := sub_pos.mpr hs₂
  have he : (∫ a in Ioi (0:ℝ), a^s * kernel b (b+k) a) =
      ∫ a in Ioi (0:ℝ), kernel (b+s) (b+k-s) a := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [kernel]
    rw [← mul_assoc,← Real.rpow_add (show 0 < x from hx)]
    congr 2 <;> ring
  rw [he,(halfline_beta hs₁' hs₂').2,(halfline_beta hb (add_pos hb hk)).2]
  have E : b+s+(b+k-s) = b+(b+k) := by ring
  rw [E]
  field_simp [(Real.Gamma_pos_of_pos hb).ne', (Real.Gamma_pos_of_pos (add_pos hb hk)).ne',
    (Real.Gamma_pos_of_pos (add_pos hb (add_pos hb hk))).ne']

theorem beta_prime_root {b k : ℝ} (hb : 0 < b) (hk : 0 < k) :
    (∫ a in Ioi (0:ℝ), a^k * kernel b (b+k) a) /
      (∫ a in Ioi (0:ℝ), kernel b (b+k) a) = 1 := by
  rw [beta_prime_moment_ratio hb hk (by linarith) (by linarith)]
  rw [show b+k-k=b by ring, mul_comm (Real.Gamma (b+k)), div_self
    (mul_ne_zero (Real.Gamma_pos_of_pos hb).ne' (Real.Gamma_pos_of_pos (add_pos hb hk)).ne')]


open scoped ENNReal

noncomputable def law (b k : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity
    (fun x => ENNReal.ofReal (kernel b (b+k) x / ∫ u in Ioi (0:ℝ), kernel b (b+k) u))

theorem actual_moment {b k s : ℝ} (hb : 0 < b) (hk : 0 < k)
    (hs₁ : -b < s) (hs₂ : s < b+k) :
    IsProbabilityMeasure (law b k) ∧
    (∫ x, x^s ∂law b k) =
      Real.Gamma (b+s) * Real.Gamma (b+k-s) / (Real.Gamma b * Real.Gamma (b+k)) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let B := ∫ x, kernel b (b+k) x ∂μ
  have hB : 0 < B := by
    dsimp [B,μ]
    rw [(halfline_beta hb (add_pos hb hk)).2]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos (add_pos hb hk)))
      (Real.Gamma_pos_of_pos (add_pos hb (add_pos hb hk)))
  have ha : ∀ᵐ x ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hden : Measurable (fun x => kernel b (b+k) x / B) := by unfold kernel; fun_prop
  have hdn : ∀ᵐ x ∂μ, 0 ≤ kernel b (b+k) x / B := by
    filter_upwards [ha] with x hx
    unfold kernel
    positivity
  have hI : Integrable (kernel b (b+k)) μ := (halfline_beta hb (add_pos hb hk)).1
  constructor
  · constructor
    change (μ.withDensity (fun x => ENNReal.ofReal (kernel b (b+k) x / B))) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hI.div_const B) hdn,
      integral_div,div_self hB.ne',ENNReal.ofReal_one]
  · change (∫ x, x^s ∂μ.withDensity (fun x => ENNReal.ofReal (kernel b (b+k) x / B))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hden.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have he : (fun x : ℝ => (ENNReal.ofReal (kernel b (b+k) x / B)).toReal • x^s) =ᵐ[μ]
        fun x => (x^s * kernel b (b+k) x) / B := by
      filter_upwards [hdn] with x hx
      rw [ENNReal.toReal_ofReal hx,smul_eq_mul]
      ring
    rw [integral_congr_ae he, integral_div]
    exact beta_prime_moment_ratio hb hk hs₁ hs₂

theorem actual_moment_root {b k : ℝ} (hb : 0 < b) (hk : 0 < k) :
    (∫ x, x^k ∂law b k) = 1 := by
  have h := (actual_moment hb hk (s := k) (by linarith) (by linarith)).2
  rw [show b+k-k=b by ring,mul_comm (Real.Gamma (b+k)),div_self
    (mul_ne_zero (Real.Gamma_pos_of_pos hb).ne' (Real.Gamma_pos_of_pos (add_pos hb hk)).ne')] at h
  exact h

end ExcursionBetaPrimeExample
