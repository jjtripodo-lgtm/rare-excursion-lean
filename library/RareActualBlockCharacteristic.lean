module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

open Complex
open scoped BigOperators
namespace RareBlockCharacteristic
noncomputable section
variable {J : Type*} [Fintype J]

def phase (u h : J → ℝ) (x : ℝ) : ℝ :=
  ∑ j, u j * Real.log (1 + h j * x)
def phase₁ (u h : J → ℝ) (x : ℝ) : ℝ :=
  ∑ j, u j * h j / (1 + h j * x)
def phase₂ (u h : J → ℝ) (x : ℝ) : ℝ :=
  ∑ j, -(u j * h j ^ 2) / (1 + h j * x)^2
def phase₃ (u h : J → ℝ) (x : ℝ) : ℝ :=
  ∑ j, 2 * u j * h j ^ 3 / (1 + h j * x)^3

private theorem linDeriv (h x : ℝ) :
    HasDerivAt (fun y : ℝ => 1+h*y) h x := by
  simpa using (hasDerivAt_const_mul (x := x) h).const_add 1

theorem phase_derivs (u h : J → ℝ) (x : ℝ)
    (hd : ∀ j, 1 + h j*x ≠ 0) :
    HasDerivAt (phase u h) (phase₁ u h x) x ∧
    HasDerivAt (phase₁ u h) (phase₂ u h x) x ∧
    HasDerivAt (phase₂ u h) (phase₃ u h x) x := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phase phase₁
    refine HasDerivAt.fun_sum (fun j _ => ?_)
    have a := ((Real.hasDerivAt_log (hd j)).comp x (linDeriv (h j) x)).const_mul (u j)
    simpa only [Function.comp_def, div_eq_mul_inv, mul_comm ((1+h j*x)⁻¹) (h j), mul_assoc] using a
  · unfold phase₁ phase₂
    refine HasDerivAt.fun_sum (fun j _ => ?_)
    have a := (hasDerivAt_const x (u j*h j)).fun_div (linDeriv (h j) x) (hd j)
    convert a using 1
    ring
  · unfold phase₂ phase₃
    refine HasDerivAt.fun_sum (fun j _ => ?_)
    have hn : (1 + h j*x)^2 ≠ 0 := pow_ne_zero _ (hd j)
    have a := (hasDerivAt_const x (-(u j*h j^2))).fun_div ((linDeriv (h j) x).pow 2) hn
    convert a using 1
    simp only [Pi.pow_apply]
    field_simp [hd j]
    ring

def osc (u h : J → ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * phase u h x)

def test (u h : J → ℝ) (x : ℝ) : ℂ :=
  osc u h x - 1 - Complex.I * (x * phase₁ u h 0 : ℝ)

def test₁ (u h : J → ℝ) (x : ℝ) : ℂ :=
  osc u h x * (Complex.I * phase₁ u h x) - Complex.I * (phase₁ u h 0 : ℝ)

def test₂ (u h : J → ℝ) (x : ℝ) : ℂ :=
  osc u h x * ((Complex.I * phase₁ u h x)^2 + Complex.I * phase₂ u h x)

def test₃ (u h : J → ℝ) (x : ℝ) : ℂ :=
  osc u h x * ((Complex.I * phase₁ u h x)^3 +
    3 * (Complex.I * phase₁ u h x) * (Complex.I * phase₂ u h x) +
    Complex.I * phase₃ u h x)

private theorem osc_deriv (u h : J → ℝ) (x : ℝ)
    (hd : ∀ j, 1 + h j*x ≠ 0) :
    HasDerivAt (osc u h) (osc u h x * (Complex.I * phase₁ u h x)) x := by
  have a := (Complex.hasDerivAt_exp (Complex.I * (phase u h x : ℂ))).comp (phase u h x : ℂ)
    (hasDerivAt_const_mul (x := (phase u h x : ℂ)) Complex.I)
  have b := a.comp_ofReal.scomp x (phase_derivs u h x hd).1
  change HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (phase u h y : ℂ))) _ x
  simpa [osc, Function.comp_def, Complex.real_smul, mul_assoc, mul_left_comm, mul_comm] using b

theorem test_derivs (u h : J → ℝ) (x : ℝ)
    (hd : ∀ j, 1 + h j*x ≠ 0) :
    HasDerivAt (test u h) (test₁ u h x) x ∧
    HasDerivAt (test₁ u h) (test₂ u h x) x ∧
    HasDerivAt (test₂ u h) (test₃ u h x) x := by
  obtain ⟨_, d₁, d₂⟩ := phase_derivs u h x hd
  have a := osc_deriv u h x hd
  have d₁' := d₁.ofReal_comp.const_mul Complex.I
  have d₂' := d₂.ofReal_comp.const_mul Complex.I
  refine ⟨?_, ?_, ?_⟩
  · have dlin := (hasDerivAt_mul_const (x := x) (phase₁ u h 0)).ofReal_comp.const_mul Complex.I
    exact (a.sub_const 1).sub dlin
  · convert (a.mul d₁').sub_const (Complex.I * (phase₁ u h 0 : ℝ)) using 1
    · rfl
    · unfold test₂
      ring
  · convert a.mul ((d₁'.pow 2).add d₂') using 1
    · rfl
    · unfold test₃
      simp only [Pi.add_apply, Pi.pow_apply]
      ring

/-- Exact Gaussian quadratic coefficient from the same finite list test used in the heavy regime. -/
theorem gaussian_coefficient (u h : J → ℝ) :
    test u h 0 = 0 ∧ test₁ u h 0 = 0 ∧
    test₂ u h 0 = -((∑ j, u j*h j : ℝ) : ℂ)^2 -
      Complex.I * ((∑ j, u j*h j^2 : ℝ) : ℂ) := by
  simp [test, test₁, test₂, osc, phase, phase₁, phase₂, Finset.sum_neg_distrib]
  rw [mul_pow, Complex.I_sq]
  ring

private theorem finite_weighted_bound (u v : J → ℝ) (n : ℕ) {B : ℝ}
    (_hB : 0 ≤ B) (hv : ∀ j, |v j| ≤ B) :
    |∑ j, u j * v j ^ n| ≤ B ^ n * ∑ j, |u j| := by
  calc
    _ ≤ ∑ j, |u j * v j ^ n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, B ^ n * |u j| := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [abs_mul, abs_pow, mul_comm (B^n)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hv j) _) (abs_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm

theorem phase_uniform_bounds (u h : J → ℝ) {H x : ℝ} (hH : 0 ≤ H)
    (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H) (hden : ∀ j, (1/2 : ℝ) ≤ 1+h j*x) :
    |phase₁ u h x| ≤ (2*H) * ∑ j, |u j| ∧
    |phase₂ u h x| ≤ (2*H)^2 * ∑ j, |u j| ∧
    |phase₃ u h x| ≤ 2*((2*H)^3 * ∑ j, |u j|) := by
  let v : J → ℝ := fun j => h j / (1+h j*x)
  have hv (j : J) : |v j| ≤ 2*H := by
    have hd : 0 < 1+h j*x := by linarith [hden j]
    rw [abs_of_nonneg (div_nonneg (hh j).1 hd.le), div_le_iff₀ hd]
    have hm := mul_le_mul_of_nonneg_left (hden j) (show 0 ≤ 2*H by positivity)
    linarith [(hh j).2]
  have hw (n : ℕ) := finite_weighted_bound u v n (show 0 ≤ 2*H by positivity) hv
  have e₁ : phase₁ u h x = ∑ j, u j * v j := by
    simp only [phase₁, v, mul_div_assoc]
  have e₂ : phase₂ u h x = -(∑ j, u j * v j ^ 2) := by
    rw [phase₂, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [v]
    rw [neg_div, div_pow, mul_div_assoc]
  have e₃ : phase₃ u h x = 2*(∑ j, u j * v j ^ 3) := by
    rw [phase₃, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [v]
    rw [div_pow]
    ring
  rw [e₁,e₂,e₃,abs_neg,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  exact ⟨by simpa only [pow_one] using hw 1, hw 2, mul_le_mul_of_nonneg_left (hw 3) (by norm_num)⟩

theorem osc_norm_one (u h : J → ℝ) (x : ℝ) : ‖osc u h x‖ = 1 := by
  simp [osc, Complex.norm_exp, Complex.mul_re]

/-- Explicit uniform norm bounds for the derivatives of the actual complex test, including
moving frequency vectors through the bound S = sum |u|. -/
theorem test_uniform_bounds (u h : J → ℝ) {H x : ℝ} (hH : 0 ≤ H)
    (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H) (hden : ∀ j, (1/2 : ℝ) ≤ 1+h j*x) :
    let S := ∑ j, |u j|
    ‖test₁ u h x‖ ≤ 4*H*S ∧
    ‖test₂ u h x‖ ≤ (2*H*S)^2 + (2*H)^2*S ∧
    ‖test₃ u h x‖ ≤ (2*H*S)^3 + 3*(2*H*S)*((2*H)^2*S) + 2*((2*H)^3*S) := by
  dsimp only
  set S := ∑ j, |u j| with eS
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  obtain ⟨h₁,h₂,h₃⟩ := phase_uniform_bounds u h hH hh hden
  have h₁0 := (phase_uniform_bounds u h hH hh (x := 0) (fun j => by simp; norm_num)).1
  have e (a : ℝ) : ‖Complex.I * (a : ℂ)‖ = |a| := by
    simp [Real.norm_eq_abs]
  refine ⟨?_, ?_, ?_⟩
  · unfold test₁
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, osc_norm_one, one_mul, e, e]
    linarith
  · unfold test₂
    rw [norm_mul, osc_norm_one, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, e, e]
    exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) h₁ _) h₂
  · unfold test₃
    rw [norm_mul, osc_norm_one, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · simp only [norm_pow, norm_mul, e]
      have e3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      rw [e3]
      exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) h₁ _)
        (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂ (abs_nonneg _) (by positivity))
    · simpa only [e] using h₃

theorem half_denominator {H h x : ℝ} (hH : 0 ≤ H) (hh : 0 ≤ h ∧ h ≤ H)
    (hx : -1/(2*(1+H)) ≤ x) : (1/2 : ℝ) ≤ 1+h*x := by
  let a : ℝ := -1/(2*(1+H))
  have ha : a ≤ 0 := by dsimp [a]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have hHa : -(1/2:ℝ) ≤ H*a := by
    dsimp only [a]
    rw [show H * (-1/(2*(1+H))) = -H/(2*(1+H)) by ring,
        le_div_iff₀ (by positivity : 0 < 2*(1+H))]
    linarith
  have hmul : H*a ≤ h*a := mul_le_mul_of_nonpos_right hh.2 ha
  have hinc : h*a ≤ h*x := mul_le_mul_of_nonneg_left hx hh.1
  linarith

theorem valid_halfline (u h : J → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H) :
    let a := -1/(2*(1+H))
    ∃ C ≥ (0 : ℝ), ∀ x ≥ a,
      HasDerivAt (test u h) (test₁ u h x) x ∧
      HasDerivAt (test₁ u h) (test₂ u h x) x ∧
      HasDerivAt (test₂ u h) (test₃ u h x) x ∧
      ‖test₁ u h x‖ ≤ C ∧ ‖test₂ u h x‖ ≤ C ∧ ‖test₃ u h x‖ ≤ C := by
  dsimp only
  let S := ∑ j, |u j|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  let A := 4*H*S
  let B := (2*H*S)^2 + (2*H)^2*S
  let D := (2*H*S)^3 + 3*(2*H*S)*((2*H)^2*S) + 2*((2*H)^3*S)
  refine ⟨A+B+D, by dsimp [A,B,D]; positivity, ?_⟩
  intro x hx
  have hden (j : J) := half_denominator hH (hh j) hx
  obtain ⟨a,b,c⟩ := test_derivs u h x (fun j => by linarith [hden j])
  obtain ⟨d,e,f⟩ := test_uniform_bounds u h hH hh hden
  change ‖test₁ u h x‖ ≤ A at d
  change ‖test₂ u h x‖ ≤ B at e
  change ‖test₃ u h x‖ ≤ D at f
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  exact ⟨a,b,c,d.trans (by linarith),e.trans (by linarith),f.trans (by linarith)⟩

end
end RareBlockCharacteristic
