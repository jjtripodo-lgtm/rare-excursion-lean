module

public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace RareGaussianLogCharacteristic

noncomputable def logLikelihood (v : ℝ≥0) (h z : ℝ) : ℝ :=
  h*z-(v:ℝ)*h^2/2

theorem law (v : ℝ≥0) (h : ℝ) :
    (gaussianReal 0 v).map (logLikelihood v h) =
      gaussianReal (-(v:ℝ)*h^2/2) (NNReal.mk (h^2) (sq_nonneg h) * v) := by
  change (gaussianReal 0 v).map ((fun z : ℝ => z - ((v:ℝ)*h^2/2)) ∘ (h * ·)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_sub_const, mul_zero, zero_sub]
  congr 1
  ring

theorem characteristic (v : ℝ≥0) (h u : ℝ) :
    charFun ((gaussianReal 0 v).map (logLikelihood v h)) u =
      Complex.exp (-(((v:ℝ):ℂ) * (h:ℂ)^2 / 2) * ((u:ℂ)*Complex.I+(u:ℂ)^2)) := by
  rw [law, charFun_gaussianReal]
  congr 1
  rw [NNReal.coe_mul, NNReal.coe_mk]
  push_cast
  ring

open scoped BigOperators in
theorem finite_grid_characteristic {ι : Type*} [Fintype ι]
    (v : ℝ≥0) (h u : ι → ℝ) :
    charFun ((gaussianReal 0 v).map
      (fun z : ℝ => ∑ i, u i * logLikelihood v (h i) z)) 1 =
      Complex.exp (-((v:ℝ):ℂ) / 2 *
        ((↑(∑ i, u i * (h i)^2 : ℝ) : ℂ) * Complex.I +
          (↑(∑ i, u i * h i : ℝ) : ℂ)^2)) := by
  let a : ℝ := ∑ i, u i * h i
  let b : ℝ := ∑ i, u i * (h i)^2
  have he : (fun z : ℝ => ∑ i, u i * logLikelihood v (h i) z) =
      (fun z : ℝ => z - (v:ℝ)*b/2) ∘ (a * ·) := by
    funext z
    calc
      _ = ∑ i, ((u i * h i) * z - ((v:ℝ)/2) * (u i * (h i)^2)) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold logLikelihood
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        simp only [Function.comp_apply]
        change a * z - (v:ℝ) / 2 * b = a * z - (v:ℝ) * b / 2
        ring
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_sub_const, mul_zero, zero_sub, charFun_gaussianReal]
  congr 1
  dsimp [a, b]
  push_cast
  ring

end RareGaussianLogCharacteristic
