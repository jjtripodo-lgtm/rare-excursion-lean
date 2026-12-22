module

public import RareBlockBudgets
public import RareLimitingGaussian
public import RareObservedPoissonEntropy

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace RareLimitRateConsistency
noncomputable section

theorem tendsto_scale_right {h : ℝ} (hh : 0<h) :
    Tendsto (fun e => h*e) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_,?_⟩
  · simpa only [id_eq,mul_zero] using (tendsto_id.const_mul h).mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · filter_upwards [(show ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e from self_mem_nhdsWithin)] with e he
    exact show 0<h*e from mul_pos hh he

theorem critical_log_scale_ratio {h : ℝ} (hh : 0<h) :
    Tendsto (fun e => Real.log ((h*e)⁻¹)/Real.log e⁻¹) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hlog : Tendsto (fun e : ℝ => Real.log e⁻¹) (𝓝[>] 0) atTop := RareBlockBudgets.log_tends
  have hInv := tendsto_inv_atTop_zero.comp hlog
  have hL := (tendsto_const_nhds (x := (1:ℝ))).sub (hInv.const_mul (Real.log h))
  rw [mul_zero,sub_zero] at hL
  apply hL.congr'
  filter_upwards [(show ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e from self_mem_nhdsWithin),
    hlog.eventually (eventually_ge_atTop 1)] with e he hl
  have hn : Real.log e⁻¹ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hl)
  change 1 - Real.log h * (Real.log e⁻¹)⁻¹ = _
  have eL : Real.log ((h*e)⁻¹) = Real.log e⁻¹ - Real.log h := by
    rw [Real.log_inv,Real.log_mul hh.ne' he.ne',Real.log_inv]
    ring
  rw [eL,sub_div,div_self hn,div_eq_mul_inv]

theorem rescale_power_rate (d : ℝ → ℝ) (n : ℝ → ℕ) {h k τ C : ℝ}
    (hh : 0<h)
    (hd : Tendsto (fun a => d a/a^k) (𝓝[>] (0:ℝ)) (𝓝 C))
    (hn : Tendsto (fun e => (n e:ℝ)*e^k) (𝓝[>] (0:ℝ)) (𝓝 τ)) :
    Tendsto (fun e => (n e:ℝ)*d (h*e)) (𝓝[>] (0:ℝ)) (𝓝 (τ*h^k*C)) := by
  have H := (hn.mul (tendsto_const_nhds (x := h^k))).mul (hd.comp (tendsto_scale_right hh))
  refine H.congr' ?_
  filter_upwards [(show ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e from self_mem_nhdsWithin)] with e he
  change ((n e:ℝ)*e^k*h^k)*(d (h*e)/(h*e)^k) = _
  rw [Real.mul_rpow hh.le he.le]
  have hp : h^k*e^k ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos hh _).ne' (Real.rpow_pos_of_pos he _).ne'
  rw [show (n e:ℝ)*e^k*h^k = (n e:ℝ)*(h^k*e^k) by ring, mul_assoc,
    mul_comm (h^k*e^k),div_mul_cancel₀ _ hp]

theorem rescale_critical_rate (d : ℝ → ℝ) (n : ℝ → ℕ) {h τ C : ℝ}
    (hh : 0<h)
    (hd : Tendsto (fun a => d a/(a^2*Real.log a⁻¹)) (𝓝[>] (0:ℝ)) (𝓝 C))
    (hn : Tendsto (fun e => (n e:ℝ)*(e^2*Real.log e⁻¹)) (𝓝[>] (0:ℝ)) (𝓝 τ)) :
    Tendsto (fun e => (n e:ℝ)*d (h*e)) (𝓝[>] (0:ℝ)) (𝓝 (τ*h^2*C)) := by
  have H := ((hn.mul (tendsto_const_nhds (x := h^2))).mul (critical_log_scale_ratio hh)).mul (hd.comp (tendsto_scale_right hh))
  rw [mul_one] at H
  refine H.congr' ?_
  have hSmall : ∀ᶠ e : ℝ in 𝓝[>] 0, h*e < 1 :=
    (((tendsto_scale_right hh).mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one))
  filter_upwards [(show ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e from self_mem_nhdsWithin),hSmall,
    RareBlockBudgets.log_tends.eventually (eventually_ge_atTop 1)] with e he hse hl
  change ((n e:ℝ)*(e^2*Real.log e⁻¹)*h^2)*(Real.log ((h*e)⁻¹)/Real.log e⁻¹) *
    (d (h*e)/((h*e)^2*Real.log ((h*e)⁻¹))) = _
  have hz : Real.log e⁻¹ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hl)
  have hZ : Real.log ((h*e)⁻¹) ≠ 0 := by
    rw [Real.log_inv]
    exact neg_ne_zero.mpr (Real.log_neg (mul_pos hh he) hse).ne
  let U := Real.log e⁻¹
  let V := Real.log ((h*e)⁻¹)
  change ((n e:ℝ)*(e^2*U)*h^2)*(V/U) * (d (h*e)/((h*e)^2*V)) = _
  field_simp [show U ≠ 0 from hz,show V ≠ 0 from hZ,hh.ne',he.ne']

theorem standard_gaussian_reverse_kl (m : ℝ) :
    (InformationTheory.klDiv (gaussianReal 0 1) (gaussianReal m 1)).toReal = m^2/2 := by
  have h := (RareLimitingGaussian.canonical_gaussian_entropy 1 m).2
  have e : RareLimitingGaussian.alternative (gaussianReal 0 1) 1 m = gaussianReal m 1 := by
    unfold RareLimitingGaussian.alternative RareLimitingGaussian.weight
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,gaussianReal_of_var_ne_zero _ one_ne_zero]
    rw [← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
    congr 1
    funext x
    unfold gaussianPDF
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    unfold gaussianPDFReal
    push_cast
    simp only [sub_zero,mul_one]
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  rw [e] at h
  simpa using h

theorem gaussian_limit_kl_eq_local_rate (d : ℝ → ℝ) (n : ℝ → ℕ) {h τ I : ℝ}
    (hh : 0<h) (hτ : 0≤τ) (hI : 0≤I)
    (hreg : (Tendsto (fun a => d a/a^2) (𝓝[>] (0:ℝ)) (𝓝 (I/2)) ∧
      Tendsto (fun e => (n e:ℝ)*e^2) (𝓝[>] (0:ℝ)) (𝓝 τ)) ∨
      (Tendsto (fun a => d a/(a^2*Real.log a⁻¹)) (𝓝[>] (0:ℝ)) (𝓝 (I/2)) ∧
      Tendsto (fun e => (n e:ℝ)*(e^2*Real.log e⁻¹)) (𝓝[>] (0:ℝ)) (𝓝 τ))) :
    Tendsto (fun e => (n e:ℝ)*d (h*e)) (𝓝[>] 0)
      (𝓝 (InformationTheory.klDiv (gaussianReal 0 1)
        (gaussianReal (h*Real.sqrt (τ*I)) 1)).toReal) := by
  rw [standard_gaussian_reverse_kl,mul_pow,Real.sq_sqrt (mul_nonneg hτ hI),
    show h^2*(τ*I)/2=τ*h^2*(I/2) by ring]
  rcases hreg with h'|h'
  · simpa only [Real.rpow_two] using rescale_power_rate d n hh
      (k := 2) (by simpa only [Real.rpow_two] using h'.1)
      (by simpa only [Real.rpow_two] using h'.2)
  · exact rescale_critical_rate d n hh h'.1 h'.2

open RareCutoffCompound in
theorem poisson_limit_kl_eq_heavy_rate (d : ℝ → ℝ) (n : ℝ → ℕ)
    {h τ κ C : ℝ} (hk1 : 1<κ) (hk2 : κ<2) (hh : 0<h) (hτ : 0<τ) (hC : 0<C)
    (hd : Tendsto (fun a => d a/a^κ) (𝓝[>] 0)
      (𝓝 (-(Real.pi/Real.sin (Real.pi*κ))*C/κ)))
    (hn : Tendsto (fun e => (n e:ℝ)*e^κ) (𝓝[>] 0) (𝓝 τ)) :
    let Q := (fullTape κ (τ*C)).map shellPointProcess
    ∃ L : Measure ℝ → ℝ, Measurable L ∧
      IsProbabilityMeasure (RareGridComparison.reweight Q L) ∧
      (∀ (f : ℝ → ℝ), Measurable f → (∀ x, 0 ≤ f x) → ∀ j : ℕ,
        (∀ x ≤ delta j, f x = 0) →
        (∫ m, observedLaplace f m ∂RareGridComparison.reweight Q L) =
          Real.exp (∫ x, (Real.exp (-f x)-1) ∂(RarePoissonIntensity.intensity κ (τ*C)).withDensity
            (fun x => ENNReal.ofReal (1+h*x)))) ∧
      Tendsto (fun e => (n e:ℝ)*d (h*e)) (𝓝[>] 0)
        (𝓝 (InformationTheory.klDiv Q (RareGridComparison.reweight Q L)).toReal) := by
  obtain ⟨L,mL,pL,eL,kL⟩ := RareLimitEntropyJoin.actual_poisson_limit_reverse_kl
    hk1 hk2 (mul_pos hτ hC) hh.le
  dsimp only at kL ⊢
  refine ⟨L,mL,pL,eL,?_⟩
  have hs : Real.sin (Real.pi*κ) < 0 := by
    have hp := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.mpr hk1))
      (show Real.pi*(κ-1)<Real.pi by nlinarith [Real.pi_pos])
    rw [show Real.pi*κ = Real.pi*(κ-1)+(1:ℕ)*Real.pi by push_cast; ring,
      Real.sin_add_nat_mul_pi]
    simpa using (neg_neg_of_pos hp)
  rw [kL,abs_of_neg hs]
  convert rescale_power_rate d n hh hd hn using 2
  ring

end
end RareLimitRateConsistency
