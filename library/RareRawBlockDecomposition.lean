module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace RareRawBlock
noncomputable section

/-- Unlabelled single-visit candidate density, read backwards through fresh
multipliers. No rare-state label occurs in these inputs. -/
def forward (c : ℝ) (A : ℕ → ℝ) (z : ℝ) : ℕ → ℝ
  | 0 => z
  | n+1 => A n * (c + forward c A z n)

def Q (A : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => A n * Q A n

def T (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, Q A (i+1)

def R (c : ℝ) (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (forward c A 0 (i+1) - 1)

def rest (c : ℝ) (A : ℕ → ℝ) (z : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (forward c A z (i+1) - 1)

theorem forward_affine (c : ℝ) (A : ℕ → ℝ) (z : ℝ) (n : ℕ) :
    forward c A z n = Q A n*z + forward c A 0 n := by
  induction n with
  | zero => simp [forward,Q]
  | succ n ih => simp only [forward,Q,ih]; ring

theorem rest_affine (c : ℝ) (A : ℕ → ℝ) (z : ℝ) (n : ℕ) :
    rest c A z n = z*T A n+R c A n := by
  unfold rest T R
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [forward_affine c A z (i+1)]
  ring

/-- Stationary deletion has this pathwise increment before the two laws are
identified in expectation. This theorem does not assume stationarity. -/
theorem block_increment {E : Type*} (g : ℝ → E) (c ε : ℝ)
    (A : ℕ → ℝ) (z : ℝ) (n : ℕ) :
    g (ε*(z-1+rest c A z n)) = g (ε*R c A n + ε*(z*(1+T A n)-1)) ∧
    g (ε*rest c A z n) = g (ε*R c A n + ε*z*T A n) := by
  rw [rest_affine c A z n]
  constructor <;> congr 1 <;> ring

/-- The centering term subtracted in the experiment proof integrates to zero
on the actual independent start/fresh-word product. -/
theorem free_centering {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (ν : Measure W) [SFinite μ] [SFinite ν]
    (z : Ω → ℝ) (φ : W → E) (ε : ℝ) (hz : ∫ x, (z x - 1) ∂μ = 0) :
    ∫ p, (ε*(z p.1-1)) • φ p.2 ∂(μ.prod ν) = 0 := by
  rw [integral_prod_smul (μ := μ) (ν := ν) (fun x => ε*(z x-1)) φ]
  rw [integral_const_mul, hz, mul_zero, zero_smul]

end
end RareRawBlock
