module

public import ExcursionNFStationaryTail
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory
namespace ExcursionNF
open RareExcursionComposition

theorem measurable_profile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] (A : ℕ → Ω → ℝ) (mA : ∀ j, Measurable (A j)) (κ : ℝ) (n : ℕ) :
    Measurable (profile μ A κ n) := by
  have qM (m : ℕ) : Measurable (fun w => prod (fun j => A j w) m) := by
    induction m with
    | zero => exact measurable_const
    | succ m ih => exact (mA m).mul ih
  have sM (m : ℕ) : Measurable (fun w => sum (fun j => A j w) m) := by
    induction m with
    | zero => exact measurable_const
    | succ m ih => exact ih.add (qM m)
  let F : ℝ × Ω → ℝ := fun z =>
    tailConst μ A κ * z.1^(-κ) * (max (prod (fun i => A i z.2) n -
      z.1*sum (fun i => A i z.2) n) 0)^κ
  have mF : Measurable F := (measurable_const.mul (measurable_fst.pow_const _)).mul
    ((((qM n).comp measurable_snd).sub (measurable_fst.mul ((sM n).comp measurable_snd))).max
      measurable_const |>.pow_const _)
  exact (mF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

end ExcursionNF
