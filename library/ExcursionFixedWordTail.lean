module

public import ExcursionMovingTail
public import RareExcursionComposition

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
namespace ExcursionMovingTail
open RareExcursionComposition

private noncomputable def mobiusColumn (A : ℕ → ℝ) (t : ℝ) (v : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => v
  | n+1 =>
    let p := mobiusColumn A t v n
    (A n * (p.1+t*p.2), p.1+p.2)

private theorem mobiusColumn_sign (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) {t : ℝ} (ht : 0 ≤ t)
    (v : ℝ × ℝ) (hv : 0 ≤ v.1 ∧ 0 ≤ v.2) (n : ℕ) :
    0 ≤ (mobiusColumn A t v n).1 ∧ 0 ≤ (mobiusColumn A t v n).2 := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    exact ⟨mul_nonneg (hA n) (add_nonneg ih.1 (mul_nonneg ht ih.2)), add_nonneg ih.1 ih.2⟩

private theorem mobiusColumn_den (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) : 0 < (mobiusColumn A t (0,1) n).2 := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    exact add_pos_of_nonneg_of_pos (mobiusColumn_sign A hA ht _ ⟨le_rfl, zero_le_one⟩ n).1 ih

private theorem mobiusColumn_cts (A : ℕ → ℝ) (v : ℝ × ℝ) (n : ℕ) :
    Continuous (fun t => (mobiusColumn A t v n).1) ∧
      Continuous (fun t => (mobiusColumn A t v n).2) := by
  induction n with
  | zero => simpa [mobiusColumn] using (⟨continuous_const (y := v.1), continuous_const (y := v.2)⟩ :
      Continuous (fun _ : ℝ => v.1) ∧ Continuous (fun _ : ℝ => v.2))
  | succ n ih =>
    exact ⟨continuous_const.mul (ih.1.add (continuous_id.mul ih.2)), ih.1.add ih.2⟩

private theorem mobiusColumn_zero (A : ℕ → ℝ) (n : ℕ) :
    mobiusColumn A 0 (1,0) n = (prod A n, sum A n) ∧
    mobiusColumn A 0 (0,1) n = (0,1) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [mobiusColumn, ih.1, ih.2, RareExcursionComposition.prod, sum, add_comm]

private theorem mobius_repr (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) {t y : ℝ}
    (ht : 0 ≤ t) (hy : 0 ≤ y) (n : ℕ) :
    forced A t y n =
      ((mobiusColumn A t (1,0) n).1*y+(mobiusColumn A t (0,1) n).1) /
      ((mobiusColumn A t (1,0) n).2*y+(mobiusColumn A t (0,1) n).2) := by
  induction n with
  | zero => simp [forced, mobiusColumn]
  | succ n ih =>
    let a := (mobiusColumn A t (1,0) n).1
    let b := (mobiusColumn A t (0,1) n).1
    let c := (mobiusColumn A t (1,0) n).2
    let d := (mobiusColumn A t (0,1) n).2
    have h1 : 0 < c*y+d := add_pos_of_nonneg_of_pos
      (mul_nonneg (mobiusColumn_sign A hA ht _ ⟨zero_le_one, le_rfl⟩ n).2 hy)
      (mobiusColumn_den A hA ht n)
    have h2 : 0 < (a+c)*y+(b+d) := by
      have h3 : 0 ≤ a*y+b :=
        add_nonneg (mul_nonneg (mobiusColumn_sign A hA ht _ ⟨zero_le_one, le_rfl⟩ n).1 hy)
          (mobiusColumn_sign A hA ht _ ⟨le_rfl, zero_le_one⟩ n).1
      nlinarith
    rw [forced, ih]
    change A n * (t+(a*y+b)/(c*y+d))/(1+(a*y+b)/(c*y+d)) =
      (A n*(a+t*c)*y+A n*(b+t*d))/((a+c)*y+(b+d))
    have hh : 1+(a*y+b)/(c*y+d) = ((a+c)*y+(b+d))/(c*y+d) := by
      apply (eq_div_iff h1.ne').2
      rw [add_mul, one_mul, div_mul_cancel₀ _ h1.ne']
      ring
    have hn : A n * (t+(a*y+b)/(c*y+d)) =
        (A n*(a+t*c)*y+A n*(b+t*d))/(c*y+d) := by
      apply (eq_div_iff h1.ne').2
      rw [mul_assoc, add_mul, div_mul_cancel₀ _ h1.ne']
      ring
    rw [hh, hn, div_div_div_cancel_right₀ h1.ne']

/-- Actual finite iterates in the manuscript's forced map, for a fixed
nonnegative multiplier word (zero multipliers allowed). -/
theorem fixed_word_tail {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (hX : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) (n : ℕ)
    (L : Filter I) (t : I → ℝ) (ht : Tendsto t L (𝓝 0))
    (htp : ∀ᶠ i in L, 0 < t i) (x κ C : ℝ) (hx : 0 < x) (hk : 0 < κ)
    (htail : Tendsto (fun y => y^κ * (μ {ω | y < X ω}).toReal) atTop (𝓝 C)) :
    Tendsto (fun i => (t i)^(-κ) * (μ {ω | x < forced A (t i) ((t i)*X ω) n}).toReal)
      L (𝓝 (C*x^(-κ)*(max (prod A n-x*sum A n) 0)^κ)) := by
  have HA := mobiusColumn_cts A (1,0) n
  have HB := mobiusColumn_cts A (0,1) n
  have hz := mobiusColumn_zero A n
  have h₁ : Tendsto (fun i => (mobiusColumn A (t i) (1,0) n).1) L (𝓝 (prod A n)) := by
    simpa only [Function.comp_def, hz.1] using HA.1.continuousAt.tendsto.comp ht
  have h₂ : Tendsto (fun i => (mobiusColumn A (t i) (0,1) n).1) L (𝓝 0) := by
    simpa only [Function.comp_def, hz.2] using HB.1.continuousAt.tendsto.comp ht
  have h₃ : Tendsto (fun i => (mobiusColumn A (t i) (1,0) n).2) L (𝓝 (sum A n)) := by
    simpa only [Function.comp_def, hz.1] using HA.2.continuousAt.tendsto.comp ht
  have h₄ : Tendsto (fun i => (mobiusColumn A (t i) (0,1) n).2) L (𝓝 1) := by
    simpa only [Function.comp_def, hz.2] using HB.2.continuousAt.tendsto.comp ht
  have hden : ∀ᶠ i in L, ∀ᵐ ω ∂μ, 0 <
      (mobiusColumn A (t i) (1,0) n).2*(t i*X ω)+(mobiusColumn A (t i) (0,1) n).2 := by
    filter_upwards [htp] with i hi
    filter_upwards [hX] with ω hw
    exact add_pos_of_nonneg_of_pos (mul_nonneg
      (mobiusColumn_sign A hA hi.le _ ⟨zero_le_one, le_rfl⟩ n).2 (mul_nonneg hi.le hw))
      (mobiusColumn_den A hA hi.le n)
  have H := moving_fractional_tail μ X hX L t _ _ _ _ _ _ _ _ _ hx hk ht htp h₁ h₂ h₃ h₄ hden htail
  apply H.congr'
  filter_upwards [htp] with i hi
  congr 2
  apply measure_congr
  filter_upwards [hX] with ω hω
  simp only [mobius_repr A hA hi.le (mul_nonneg hi.le hω) n]
end ExcursionMovingTail
