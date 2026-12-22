module

public import ExcursionBetaPrimeExample
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace ExcursionBetaPrimeExample

theorem law_ae_pos (b k : ℝ) : ∀ᵐ x ∂law b k, 0 < x :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (μ := volume) measurableSet_Ioi)

theorem law_moment_integrable {b k s : ℝ} (hb : 0 < b) (hk : 0 < k)
    (hs₁ : -b < s) (hs₂ : s < b+k) :
    Integrable (fun x : ℝ => x^s) (law b k) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let B := ∫ x, kernel b (b+k) x ∂μ
  have hB : 0 < B := by
    dsimp [B,μ]
    rw [(halfline_beta hb (add_pos hb hk)).2]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos (add_pos hb hk)))
      (Real.Gamma_pos_of_pos (add_pos hb (add_pos hb hk)))
  have md : Measurable (fun x => ENNReal.ofReal (kernel b (b+k) x / B)) :=
    (by unfold kernel; fun_prop : Measurable (fun x => kernel b (b+k) x / B)).ennreal_ofReal
  change Integrable (fun x : ℝ => x^s) (μ.withDensity (fun x => ENNReal.ofReal (kernel b (b+k) x/B)))
  rw [integrable_withDensity_iff_integrable_smul' md (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hi : Integrable (fun x => kernel (b+s) (b+k-s) x/B) μ :=
    (halfline_beta (show 0 < b+s by linarith) (sub_pos.mpr hs₂)).1.div_const B
  apply hi.congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  have he : kernel (b+s) (b+k-s) x = x^s * kernel b (b+k) x := by
    unfold kernel
    rw [← mul_assoc,← Real.rpow_add hx']
    congr 2 <;> ring
  rw [he,ENNReal.toReal_ofReal (by unfold kernel; positivity),smul_eq_mul]
  ring

noncomputable def logGamma (x : ℝ) := Real.log (Real.Gamma x)

theorem tilted_log_gamma_derivatives {b k : ℝ} (hb : 0 < b) (hk : 0 < k) :
    (∫ x, x^k * Real.log x ∂law b k) = deriv logGamma (b+k) - deriv logGamma b := by
  let μ := law b k
  have hopen : Ioo (-b) (b+k) ⊆ interior (integrableExpSet Real.log μ) := by
    apply interior_maximal _ isOpen_Ioo
    intro s hs
    apply (law_moment_integrable hb hk hs.1 hs.2).congr
    filter_upwards [law_ae_pos b k] with x hx
    rw [Real.rpow_def_of_pos hx,mul_comm]
  have hkI : k ∈ Ioo (-b) (b+k) := ⟨by linarith,by linarith⟩
  have hmg := hasDerivAt_mgf (hopen hkI)
  let c := Real.Gamma b*Real.Gamma (b+k)
  let F := fun s : ℝ => Real.Gamma (b+s)*Real.Gamma (b+k-s)/c
  have hEq : mgf Real.log μ =ᶠ[𝓝 k] F := by
    filter_upwards [isOpen_Ioo.mem_nhds hkI] with s hs
    unfold mgf F
    have hE : (fun x => Real.exp (s*Real.log x)) =ᵐ[μ] fun x => x^s := by
      filter_upwards [law_ae_pos b k] with x hx
      rw [Real.rpow_def_of_pos hx,mul_comm]
    rw [integral_congr_ae hE]
    exact (actual_moment hb hk hs.1 hs.2).2
  have hL : HasDerivAt (fun s : ℝ => Real.Gamma (b+s)) (deriv Real.Gamma (b+k)) k :=
    ((Real.hasDerivAt_Gamma_of_pos (add_pos hb hk)).differentiableAt.hasDerivAt.comp k
      ((hasDerivAt_id k).const_add b)).congr_deriv (mul_one _)
  have hR : HasDerivAt (fun s : ℝ => Real.Gamma (b+k-s)) (-deriv Real.Gamma b) k := by
    have he : b+k-k=b := by ring
    have hh : HasDerivAt (fun s : ℝ => b+k-s) (-1) k := (hasDerivAt_id k).const_sub (b+k)
    have hg : DifferentiableAt ℝ Real.Gamma (b+k-k) := by
      rw [he]
      exact (Real.hasDerivAt_Gamma_of_pos hb).differentiableAt
    exact (hg.hasDerivAt.comp k hh).congr_deriv (by rw [he,mul_neg_one])
  have hF := (hL.mul hR).div_const c
  have hh := (hF.congr_of_eventuallyEq hEq).unique hmg
  have htilt : (∫ x, Real.log x * Real.exp (k*Real.log x) ∂μ) =
      ∫ x, x^k * Real.log x ∂μ := by
    apply integral_congr_ae
    filter_upwards [law_ae_pos b k] with x hx
    rw [Real.rpow_def_of_pos hx,mul_comm (Real.log x) _,mul_comm (Real.log x) k]
  change _ = (∫ x, Real.log x * Real.exp (k*Real.log x) ∂μ) at hh
  rw [htilt,show b+k-k=b by ring] at hh
  have hlog (x : ℝ) (hx : 0 < x) : deriv logGamma x =
      (Real.Gamma x)⁻¹ * deriv Real.Gamma x :=
    ((Real.hasDerivAt_log (Real.Gamma_pos_of_pos hx).ne').comp x
      (Real.hasDerivAt_Gamma_of_pos hx).differentiableAt.hasDerivAt).deriv
  rw [← hh,hlog _ (add_pos hb hk),hlog _ hb]
  dsimp [c]
  field_simp [(Real.Gamma_pos_of_pos hb).ne',(Real.Gamma_pos_of_pos (add_pos hb hk)).ne']
  ring

end ExcursionBetaPrimeExample
