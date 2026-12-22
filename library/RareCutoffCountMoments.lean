module

public import RareCutoffCompound
public import Mathlib.Probability.Moments.Variance

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace RareCutoffCompound
noncomputable section
-- Dependent mark spaces, variance rewrites, and cast arithmetic need extra elaboration budget.
set_option maxHeartbeats 850000

theorem weight_first (r : ℝ) : HasSum (fun n : ℕ => weight r n * (n:ℝ)) r := by
  have h := (weight_hasSum r).mul_right r
  have hshift (n : ℕ) : weight r (n+1)*((n+1:ℕ):ℝ) = weight r n*r := by
    simp only [weight,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    have h₁ : (n.factorial:ℝ) ≠ 0 := by positivity
    have h₂ : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp [h₁,h₂]
  have ht : HasSum (fun n : ℕ => weight r (n+1)*((n+1:ℕ):ℝ)) r := by
    simpa only [hshift,one_mul] using h
  have ht' := (hasSum_nat_add_iff (f := fun n : ℕ => weight r n * (n:ℝ)) 1).1 ht
  simpa [Finset.sum_range_one] using ht'

theorem weight_factorial_second (r : ℝ) :
    HasSum (fun n : ℕ => weight r n * ((n:ℝ)*((n:ℝ)-1))) (r^2) := by
  have h := (weight_hasSum r).mul_right (r^2)
  have hshift (n : ℕ) : weight r (n+2)*(((n+2:ℕ):ℝ)*(((n+2:ℕ):ℝ)-1)) =
      weight r n*r^2 := by
    rw [show n+2=(n+1)+1 by omega]
    simp only [weight,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    have h₁ : (n.factorial:ℝ) ≠ 0 := by positivity
    have h₂ : (n:ℝ)+1 ≠ 0 := by positivity
    have h₃ : (n:ℝ)+1+1 ≠ 0 := by positivity
    field_simp [h₁,h₂,h₃]
    ring
  have ht : HasSum (fun n : ℕ => weight r (n+2)*(((n+2:ℕ):ℝ)*(((n+2:ℕ):ℝ)-1))) (r^2) := by
    simpa only [hshift,one_mul] using h
  have ht' := (hasSum_nat_add_iff (f := fun n : ℕ =>
    weight r n * ((n:ℝ)*((n:ℝ)-1))) 2).1 ht
  simpa [Finset.sum_range_succ, Finset.sum_range_one] using ht'

theorem weight_second (r : ℝ) : HasSum (fun n : ℕ => weight r n * (n:ℝ)^2) (r^2+r) := by
  convert (weight_factorial_second r).add (weight_first r) using 1
  funext n
  ring

end
end RareCutoffCompound
