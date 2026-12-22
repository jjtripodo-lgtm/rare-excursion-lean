module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace ExcursionBinomialCorrector
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
def increment (M : ℕ → K) (k : ℕ) : K := ∑ j ∈ Finset.range k, (k.choose j : K) * M j
def normalizedRow (M : ℕ → K) (i : ℕ) : K :=
  1 / (i+1:ℕ) + ∑ j ∈ Finset.range i, (i.choose j : K) * M (j+1) / (j+1:ℕ)

theorem row_eq_increment (M : ℕ → K) (hM : M 0 = 1) (i : ℕ) :
    normalizedRow M i = increment M (i+1) / (i+1:ℕ) := by
  unfold normalizedRow increment
  rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, hM, add_div]
  rw [add_comm (1 / ((i+1:ℕ):K))]
  congr 1
  simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [← div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro j hj
  have h : ((i+1:ℕ):K) * (i.choose j : K) =
      ((i+1).choose (j+1) : K) * ((j+1:ℕ):K) := by
    exact_mod_cast Nat.add_one_mul_choose_eq i j
  have hi0 : ((i+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj0 : ((j+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply (div_eq_div_iff hj0 hi0).2
  calc
    _ = (((i+1:ℕ):K) * (i.choose j : K)) * M (j+1) := by ring
    _ = _ := by rw [h]; ring

omit [CharZero K] in
theorem pointwise_binomial (x : K) (k : ℕ) :
    (1+x)^k-x^k = increment (fun j => x^j) k := by
  rw [add_comm (1:K), add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
  unfold increment
  rw [add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro j hj
  ring

omit [CharZero K] in
theorem finite_law_increment {ι : Type*} (s : Finset ι) (w X : ι → K) (k : ℕ) :
    (∑ a ∈ s, w a * ((1+X a)^k-(X a)^k)) =
      increment (fun j => ∑ a ∈ s, w a * (X a)^j) k := by
  simp_rw [pointwise_binomial, increment, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem stationary_zero_corrector (M S m d : ℕ → K) (i : ℕ)
    (h0 : M 0 = 1) (hm : M (i+1) = m (i+1) * S (i+1))
    (hs : S (i+1) = M (i+1) + increment M (i+1))
    (hd : (1-m (i+1))*d i = normalizedRow M i)
    (hreg : m (i+1) ≠ 1) :
    d i = S (i+1)/(i+1:ℕ) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hreg))
  rw [hd, row_eq_increment M h0, ← mul_div_assoc]
  congr 1
  linear_combination -hs - hm

theorem resonance_finite {ι : Type*} (s : Finset ι) (w X : ι → K)
    (hw : ∑ a ∈ s, w a = 1) (i : ℕ) :
    (-1:K)^i * normalizedRow (fun j => ∑ a ∈ s, w a*(X a)^j) i =
      (-1:K)^i * ((∑ a ∈ s, w a*((1+X a)^(i+1)-(X a)^(i+1))) / (i+1:ℕ)) := by
  have h0 : (∑ a ∈ s, w a*(X a)^0) = 1 := by simpa using hw
  rw [row_eq_increment _ h0, finite_law_increment]


open MeasureTheory
theorem measure_increment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (k : ℕ) (h : ∀ j < k, Integrable (fun ω => X ω ^ j) μ) :
    Integrable (fun ω => (1+X ω)^k-(X ω)^k) μ ∧
    (∫ ω, ((1+X ω)^k-(X ω)^k) ∂μ) =
      increment (fun j => ∫ ω, X ω^j ∂μ) k := by
  have hs (j : ℕ) (hj : j ∈ Finset.range k) :
      Integrable (fun ω => (k.choose j:ℝ)*X ω^j) μ :=
    (h j (Finset.mem_range.mp hj)).const_mul _
  constructor
  · simpa only [pointwise_binomial, increment] using
      (integrable_finsetSum (Finset.range k) hs)
  · simp only [pointwise_binomial, increment]
    rw [integral_finsetSum _ hs]
    simp only [integral_const_mul]

theorem resonance_measure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (i : ℕ)
    (h : ∀ j < i+1, Integrable (fun ω => X ω ^ j) μ) :
    (-1:ℝ)^i * normalizedRow (fun j => ∫ ω, X ω^j ∂μ) i =
      (-1:ℝ)^i * ((∫ ω, ((1+X ω)^(i+1)-(X ω)^(i+1)) ∂μ)/(i+1:ℕ)) := by
  have h0 : (∫ ω, X ω^0 ∂μ) = 1 := by simp
  rw [row_eq_increment _ h0, (measure_increment μ X (i+1) h).2]

end ExcursionBinomialCorrector
