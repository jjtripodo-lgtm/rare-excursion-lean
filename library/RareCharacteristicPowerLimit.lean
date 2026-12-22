module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

open Filter Topology
namespace RareCharacteristicProduct

private theorem power_error {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x^n-y^n‖ ≤ (n:ℝ)*‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : x^(n+1)-y^(n+1) = x*(x^n-y^n)+(x-y)*y^n := by ring
    rw [he, Nat.cast_succ, add_mul, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have hp : ‖y^n‖ ≤ 1 := by
      rw [norm_pow]
      simpa using pow_le_pow_left₀ (norm_nonneg y) hy n
    exact add_le_add
      ((mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans (by simpa using ih))
      (by simpa using mul_le_mul_of_nonneg_left hp (norm_nonneg (x-y)))

theorem characteristic_power_bound {v : ℂ} (hv : ‖v‖ ≤ 1)
    (hchar : ‖1+v‖ ≤ 1) (n : ℕ) :
    ‖(1+v)^n-Complex.exp ((n:ℂ)*v)‖ ≤ (n:ℝ)*‖v‖^2 := by
  have hre : v.re ≤ 0 := by
    have H := (Complex.re_le_norm (1+v)).trans hchar
    simpa [Complex.add_re] using (le_of_add_le_add_left (show 1+v.re ≤ 1+0 by simpa using H))
  have hexp : ‖Complex.exp v‖ ≤ 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr hre
  rw [Complex.exp_nat_mul]
  refine (power_error hchar hexp n).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [show 1+v-Complex.exp v = -(Complex.exp v-1-v) by ring, norm_neg]
  exact Complex.norm_exp_sub_one_sub_id_le hv

/-- Standard contraction-disc triangular characteristic product passage with
an explicit second-order error bound and no logarithm branch choice. -/
theorem characteristic_power_limit {X : Type*} {l : Filter X}
    (N : X → ℕ) (v : X → ℂ) (w : ℂ)
    (hv : Tendsto v l (𝓝 0)) (hN : Tendsto (fun a => (N a:ℂ)*v a) l (𝓝 w))
    (hchar : ∀ᶠ a in l, ‖1+v a‖ ≤ 1) :
    Tendsto (fun a => (1+v a)^(N a)) l (𝓝 (Complex.exp w)) := by
  have hp : Tendsto (fun a => Complex.exp ((N a:ℂ)*v a)) l (𝓝 (Complex.exp w)) :=
    Complex.continuous_exp.continuousAt.tendsto.comp hN
  have hsmall : ∀ᶠ a in l, ‖v a‖ ≤ 1 := by
    have ht : Tendsto (fun a => ‖v a‖) l (𝓝 0) := by simpa using hv.norm
    exact (ht.eventually (Iio_mem_nhds zero_lt_one)).mono (fun x hx => hx.le)
  have hpow : Tendsto (fun a => (N a:ℝ)*‖v a‖^2) l (𝓝 0) := by
    have h := hN.norm.mul hv.norm
    simpa [norm_mul, pow_two, mul_assoc] using h
  have hdiff : Tendsto (fun a => (1+v a)^(N a) - Complex.exp ((N a:ℂ)*v a))
      l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hpow
    filter_upwards [hsmall,hchar] with a ha hb
    exact characteristic_power_bound ha hb (N a)
  simpa using hdiff.add hp

end RareCharacteristicProduct
