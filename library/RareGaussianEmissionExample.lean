module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace ExcursionGaussianExample
noncomputable section

def ratio (θ x : ℝ) := Real.exp (θ*x-θ^2/2)
def logA (q θ x : ℝ) := Real.log q+θ*x-θ^2/2
def A (q θ x : ℝ) := q*ratio θ x
def ψ (q θ s : ℝ) := s*Real.log q+θ^2*s*(s-1)/2
def κ (q θ : ℝ) := 1+2*Real.log (1/q)/θ^2

theorem gaussian_emission_density (θ : ℝ) :
    (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (ratio θ x)) = gaussianReal θ 1 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero]
  rw [← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold ratio; fun_prop)]
  congr 1
  funext x
  unfold gaussianPDF ratio
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  unfold gaussianPDFReal
  push_cast
  simp only [sub_zero, mul_one]
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem A_eq (q θ x : ℝ) (hq : 0<q) : A q θ x = Real.exp (logA q θ x) := by
  rw [A,ratio,logA, show Real.log q+θ*x-θ^2/2 = Real.log q+(θ*x-θ^2/2) by ring,
    Real.exp_add,Real.exp_log hq]

theorem exp_logA_scaled (q θ s x : ℝ) :
    Real.exp (s * logA q θ x) =
      Real.exp (s*(Real.log q-θ^2/2))*Real.exp ((s*θ)*x) := by
  rw [← Real.exp_add]
  congr 1
  unfold logA
  ring

theorem exp_logA_integrable (q θ s : ℝ) :
    Integrable (fun x => Real.exp (s*logA q θ x)) (gaussianReal 0 1) := by
  simp_rw [exp_logA_scaled]
  exact (integrable_exp_mul_gaussianReal (s*θ)).const_mul _

theorem mgf_logA (q θ : ℝ) : mgf (logA q θ) (gaussianReal 0 1) = fun s => Real.exp (ψ q θ s) := by
  funext s
  unfold mgf
  simp_rw [exp_logA_scaled]
  rw [integral_const_mul]
  change Real.exp (s*(Real.log q-θ^2/2))*mgf id (gaussianReal 0 1) (s*θ) = _
  rw [mgf_id_gaussianReal,← Real.exp_add]
  congr 1
  push_cast
  unfold ψ
  ring

theorem multiplier_moments {q : ℝ} (hq : 0<q) (θ s : ℝ) :
    Integrable (fun x => (A q θ x)^s) (gaussianReal 0 1) ∧
      (∫ x, (A q θ x)^s ∂gaussianReal 0 1) = Real.exp (ψ q θ s) := by
  have he (x) : (A q θ x)^s = Real.exp (s*logA q θ x) := by
    rw [A_eq _ _ _ hq, ← Real.exp_mul, mul_comm]
  simp_rw [he]
  exact ⟨exp_logA_integrable _ _ _,congrFun (mgf_logA q θ) s⟩

theorem ratio_moments (θ s : ℝ) :
    Integrable (fun x => (ratio θ x)^s) (gaussianReal 0 1) ∧
      (∫ x, (ratio θ x)^s ∂gaussianReal 0 1) = Real.exp (θ^2*s*(s-1)/2) := by
  have e (x : ℝ) : A 1 θ x = ratio θ x := by simp [A]
  simpa only [e,ψ,Real.log_one,mul_zero,zero_add] using
    multiplier_moments (by norm_num : (0:ℝ)<1) θ s

theorem logA_exp_domain (q θ : ℝ) : integrableExpSet (logA q θ) (gaussianReal 0 1) = univ := by
  ext s
  simp [integrableExpSet,exp_logA_integrable]

theorem tilted_log_moment {q : ℝ} (hq : 0<q) (θ s : ℝ) :
    Integrable (fun x => (A q θ x)^s*Real.log (A q θ x)) (gaussianReal 0 1) ∧
    (∫ x, (A q θ x)^s*Real.log (A q θ x) ∂gaussianReal 0 1) =
      Real.exp (ψ q θ s)*(Real.log q+θ^2*(2*s-1)/2) := by
  have hm : s ∈ interior (integrableExpSet (logA q θ) (gaussianReal 0 1)) := by
    rw [logA_exp_domain,interior_univ]; trivial
  have h := hasDerivAt_mgf hm
  rw [mgf_logA] at h
  have hψ : HasDerivAt (ψ q θ) (Real.log q+θ^2*(2*s-1)/2) s := by
    have H := ((hasDerivAt_id s).mul_const (Real.log q)).add
      ((((hasDerivAt_id s).const_mul (θ^2)).mul ((hasDerivAt_id s).sub_const 1)).div_const 2)
    convert H using 1
    · unfold ψ; rfl
    · simp; ring
  have ht := h.unique hψ.exp
  have he (x) : (A q θ x)^s*Real.log (A q θ x) =
      logA q θ x * Real.exp (s*logA q θ x) := by
    rw [A_eq _ _ _ hq,Real.log_exp,← Real.exp_mul]
    ring_nf
  simp_rw [he]
  have hI := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hm 1
  exact ⟨by simpa only [pow_one] using hI,ht⟩

theorem exact_root {q θ : ℝ} (hq : 0<q) (hq1 : q<1) (hθ : 0<θ) :
    1 < κ q θ ∧
    (∫ x, (A q θ x)^(κ q θ) ∂gaussianReal 0 1) = 1 ∧
    (∫ x, (A q θ x)^(κ q θ)*Real.log (A q θ x) ∂gaussianReal 0 1) = κ q θ*θ^2/2 := by
  have hlog : Real.log q < 0 := Real.log_neg hq hq1
  have ht : θ^2 ≠ 0 := pow_ne_zero _ hθ.ne'
  have hk : (κ q θ-1)*θ^2 = -2*Real.log q := by
    unfold κ
    rw [one_div,Real.log_inv]
    field_simp [ht]
    ; ring
  have hp : 1 < κ q θ := by
    unfold κ
    rw [one_div,Real.log_inv]
    linarith [div_pos (show 0<2*(-Real.log q) by linarith) (sq_pos_of_pos hθ)]
  have he : ψ q θ (κ q θ) = 0 := by
    unfold ψ
    have e := congrArg (fun x : ℝ => κ q θ*x) hk
    nlinarith only [e]
  have hl : Real.log q+θ^2*(2*κ q θ-1)/2 = κ q θ*θ^2/2 := by nlinarith only [hk]
  refine ⟨hp,?_,?_⟩
  · rw [(multiplier_moments hq θ _).2,he,Real.exp_zero]
  · rw [(tilted_log_moment hq θ _).2,he,Real.exp_zero,one_mul,hl]

theorem gaussian_multiplier_nonarithmetic {q θ : ℝ} (hq : 0<q) (hθ : 0<θ) (c : ℝ) :
    ¬ (∀ᵐ x ∂gaussianReal 0 1, Real.log (A q θ x) ∈ AddSubgroup.zmultiples c) := by
  intro h
  let S : Set ℝ := range (fun n : ℤ => (n • c-Real.log q+θ^2/2)/θ)
  have hs : S.Countable := countable_range _
  have h0 : gaussianReal 0 1 S = 0 :=
    gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero (hs.measure_zero volume)
  have he : ∀ᵐ x ∂gaussianReal 0 1, x ∈ S := by
    filter_upwards [h] with x hx
    rw [A_eq _ _ _ hq,Real.log_exp] at hx
    obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    refine ⟨n,?_⟩
    change (n • c-Real.log q+θ^2/2)/θ = x
    rw [hn,logA]
    field_simp [hθ.ne']
    ring
  have he' : gaussianReal 0 1 S = 1 := by
    exact (measure_congr (show S =ᵐ[gaussianReal 0 1] (univ : Set ℝ) from ae_eq_univ.mpr he)).trans measure_univ
  rw [h0] at he'
  exact zero_ne_one he'

theorem gaussian_second_moment {q : ℝ} (hq : 0<q) (θ : ℝ) :
    (∫ x, (A q θ x)^2 ∂gaussianReal 0 1) = q^2 * Real.exp (θ^2) := by
  have H := (multiplier_moments hq θ 2).2
  simp only [Real.rpow_two] at H
  rw [H,ψ]
  have E : (2:ℝ)*Real.log q+θ^2*2*(2-1)/2 = 2*Real.log q+θ^2 := by ring
  rw [E,show 2*Real.log q+θ^2 = Real.log q+Real.log q+θ^2 by ring,Real.exp_add,
    Real.exp_add,Real.exp_log hq,pow_two q]

theorem gaussian_regime_criterion {q θ : ℝ} (hq : 0<q) :
    (∫ x, (A q θ x)^2 ∂gaussianReal 0 1) < 1 ↔ θ^2 < 2*Real.log (1/q) := by
  have H : q^2*Real.exp (θ^2) = Real.exp (2*Real.log q + θ^2) := by
    rw [show 2*Real.log q+θ^2 = Real.log q+Real.log q+θ^2 by ring, Real.exp_add, Real.exp_add,
      Real.exp_log hq,pow_two q]
  rw [gaussian_second_moment hq,H]
  conv_lhs => arg 2; rw [← Real.exp_zero]
  rw [Real.exp_lt_exp,one_div,Real.log_inv]
  constructor <;> intro hh <;> linarith

theorem regular_gaussian_information {q : ℝ} (hq : 0<q) (θ : ℝ) :
    (((∫ x, (ratio θ x)^2 ∂gaussianReal 0 1)-1)/
      (1-(∫ x, (A q θ x)^2 ∂gaussianReal 0 1)))*((1+q)/(1-q)) =
    (Real.exp (θ^2)-1)*(1+q)/((1-q)*(1-q^2*Real.exp (θ^2))) := by
  have hr := (ratio_moments θ 2).2
  simp only [Real.rpow_two] at hr
  rw [hr,gaussian_second_moment hq,show θ^2*2*(2-1)/2 = θ^2 by ring,
    div_mul_div_comm,mul_comm (1-q)]

theorem critical_gaussian_information {q θ : ℝ} (hq : 0<q) (hq1 : q<1) (hθ : 0<θ)
    (hc : θ^2 = 2*Real.log (1/q)) :
    (1+q)^2/(q^2*(∫ x, (A q θ x)^2*Real.log (A q θ x) ∂gaussianReal 0 1)) =
    (1+q)^2/(2*q^2*Real.log (1/q)) := by
  have hκ : κ q θ = 2 := by
    unfold κ
    rw [← hc,div_self (pow_ne_zero _ hθ.ne')]
    norm_num
  have H := (exact_root hq hq1 hθ).2.2
  rw [hκ] at H
  simp only [Real.rpow_two] at H
  rw [H,hc]
  ring_nf

end
end ExcursionGaussianExample
