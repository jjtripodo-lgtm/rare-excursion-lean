module

public import RareExcursionStatements
public import ExcursionAllRoots

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.Operator ENNReal NNReal Classical

namespace RareExcursionMatrixPublished
open RareExcursionMatrixSpec

private theorem product_eq_native (s : ℝ) (A : ℕ → ℝ) (n : ℕ) :
    RareExcursionMatrixSpec.product s A n = ExcursionMatrixPath.product s A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change RareExcursionMatrixSpec.transfer s (A n) *
      RareExcursionMatrixSpec.product s A n =
      (ExcursionMatrixPath.transfer s (A n)) * ExcursionMatrixPath.product s A n
    rw [ih]
    rfl

private theorem growth_eq_native (s : ℝ) (A : ℕ → ℝ) (n : ℕ) :
    RareExcursionMatrixSpec.growth s A n = ExcursionTerminalCorrection.growth s A n := by
  unfold RareExcursionMatrixSpec.growth ExcursionTerminalCorrection.growth
  rw [product_eq_native]

universe u
theorem matrix_coefficient :
    MatrixCoefficientStatement.{u} := by
  intro κ hk
  let ell : ℕ → (ℕ → ℝ) → ℝ := ExcursionActualRational.regularExpr (degree κ)
  refine ⟨ell, (fun j _ => ExcursionActualRational.regularExpr_rational (degree κ) (j+1)), ?_⟩
  intro Ω _ μ _ A hA hpos hind hiid hnot hInt hroot hna
  obtain ⟨hg, hlim, hnonzero, hdelta, hmean, hinfinite, hrat⟩ :=
    ExcursionAllRoots.actual_all_positive_roots μ A hA hpos hind hiid hnot hk hInt hroot hna
  have hp (t : ℝ) : ExcursionAllRoots.polynomial μ A κ t =
      polynomial (degree κ) ell (moments μ (A 0)) t := by
    unfold ExcursionAllRoots.polynomial polynomial
    apply Finset.sum_congr rfl
    intro j hj
    rw [(hrat j (Finset.mem_range.mp hj)).2.2]
    rfl
  have hgSpec : ∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ x ∂μ,
      Tendsto (fun n => growth (Real.sqrt t) (fun i => A i x) n)
        atTop (𝓝 (ExcursionPhysicalLambda.stationaryRate μ A t)) := by
    intro t ht
    simpa only [growth_eq_native] using hg t ht
  refine ⟨ExcursionPhysicalLambda.stationaryRate μ A, hgSpec, (fun j hj => (hrat j hj).2.1),
    ?_, hnonzero, hdelta, hmean, hinfinite⟩
  change Tendsto (fun t => (ExcursionPhysicalLambda.stationaryRate μ A t -
    polynomial (degree κ) ell (moments μ (A 0)) t) / ExcursionAllRoots.scale κ t)
    (𝓝[>] 0) (𝓝 (ExcursionAllRoots.coefficient μ A κ))
  simpa only [hp] using hlim

end RareExcursionMatrixPublished
