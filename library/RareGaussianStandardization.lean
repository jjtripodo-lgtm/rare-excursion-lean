module

public import RareSequenceComparison
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace RarePhysicalFamilyApprox
open RareSequenceComparison RareExperimentTriangle

/-- For positive information, the score convention N(vh,v) and paper's
N(h√v,1) are exactly equivalent by a parameter-independent rescaling. -/
theorem gaussian_standardization {v : ℝ≥0} (hv : 0 < v) (H : ℝ) :
    compare (fun h => gaussianReal ((v:ℝ)*h) v)
      (fun h => gaussianReal (h*Real.sqrt (v:ℝ)) 1) (Icc 0 H) 0 := by
  let r := Real.sqrt (v:ℝ)
  have hvR : 0 < (v:ℝ) := by exact_mod_cast hv
  have hr : 0 < r := Real.sqrt_pos.2 hvR
  have hr2 : r^2 = (v:ℝ) := Real.sq_sqrt hvR.le
  let F : Kernel ℝ ℝ := Kernel.deterministic (fun x : ℝ => x/r) (by fun_prop)
  let G : Kernel ℝ ℝ := Kernel.deterministic (fun x : ℝ => x*r) (by fun_prop)
  refine ⟨F,G,inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _)),
    inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _)),?_⟩
  intro h _
  have hF : F ∘ₘ gaussianReal ((v:ℝ)*h) v = gaussianReal (h*r) 1 := by
    dsimp only [F]
    rw [Measure.deterministic_comp_eq_map,gaussianReal_map_div_const]
    congr 1
    · rw [← hr2]
      field_simp
    · have e : NNReal.mk (r^2) (sq_nonneg r) = v := Subtype.ext hr2
      rw [e,div_self hv.ne']
  have hG : G ∘ₘ gaussianReal (h*r) 1 = gaussianReal ((v:ℝ)*h) v := by
    dsimp only [G]
    rw [Measure.deterministic_comp_eq_map,gaussianReal_map_mul_const]
    congr 1
    · calc
        _ = r^2*h := by ring
        _ = _ := by rw [hr2]
    · rw [mul_one]
      exact (show NNReal.mk (r^2) (sq_nonneg r) = v from Subtype.ext hr2)
  change eventBound (F ∘ₘ gaussianReal ((v:ℝ)*h) v) (gaussianReal (h*r) 1) 0 ∧
    eventBound (G ∘ₘ gaussianReal (h*r) 1) (gaussianReal ((v:ℝ)*h) v) 0
  simp only [hF,hG,eventBound,sub_self,abs_zero,le_refl,implies_true,and_self]

end RarePhysicalFamilyApprox
