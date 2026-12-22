module

public import ExcursionFixedWordTail
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
namespace ExcursionMovingTail
open RareExcursionComposition

private theorem measurable_forced_word {Α : Type*} [MeasurableSpace Α]
    (A : ℕ → Α → ℝ) (hm : ∀ j, Measurable (A j)) (t : ℝ) {Y : Α → ℝ}
    (hy : Measurable Y) (n : ℕ) :
    Measurable (fun α => forced (fun j => A j α) t (Y α) n) := by
  induction n with
  | zero => exact hy
  | succ n ih =>
    exact ((hm n).mul (measurable_const.add ih)).div (measurable_const.add ih)

/-- Exact fixed-depth tail averaged over actual independent input and word.
The finite word law is unrestricted; finite κ-moments of its product and
affine drive are the precise domination assumptions. -/
theorem independent_fixed_depth_tail {Ω Α I : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Α) [IsProbabilityMeasure ν] (X : Ω → ℝ) (hxM : Measurable X)
    (hX : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (A : ℕ → Α → ℝ) (hM : ∀ j, Measurable (A j)) (hA : ∀ j a, 0 ≤ A j a)
    (n : ℕ) (L : Filter I) [L.IsCountablyGenerated] (t : I → ℝ)
    (ht : Tendsto t L (𝓝 0)) (htp : ∀ᶠ i in L, 0 < t i)
    (x κ C K : ℝ) (hx : 0 < x) (hk : 0 < κ) (hK : 0 ≤ K)
    (htail : Tendsto (fun y => y^κ * (μ {ω | y < X ω}).toReal) atTop (𝓝 C))
    (hcap : ∀ y > 0, (μ {ω | y < X ω}).toReal ≤ K*y^(-κ))
    (hprod : Integrable (fun a => (RareExcursionComposition.prod (fun j => A j a) n)^κ) ν)
    (hdrive : Integrable (fun a => (drive (fun j => A j a) n)^κ) ν) :
    Tendsto (fun i => (t i)^(-κ) * ((ν.prod μ) {z : Α × Ω |
      x < forced (fun j => A j z.1) (t i) (t i*X z.2) n}).toReal) L
      (𝓝 (∫ a, C*x^(-κ)*(max (RareExcursionComposition.prod (fun j => A j a) n -
        x*sum (fun j => A j a) n) 0)^κ ∂ν)) := by
  let E (i : I) : Set (Α × Ω) := {z | x < forced (fun j => A j z.1) (t i) (t i*X z.2) n}
  have hE (i : I) : MeasurableSet (E i) := measurableSet_lt measurable_const
    (measurable_forced_word (fun j (z : Α × Ω) => A j z.1) (fun j => (hM j).comp measurable_fst) _
      (measurable_const.mul (hxM.comp measurable_snd)) n)
  let G (i : I) (a : Α) := μ {ω | x < forced (fun j => A j a) (t i) (t i*X ω) n}
  have hmG (i : I) : Measurable (G i) :=
    measurable_measure_prodMk_left (ν := μ) (hE i)
  have hfub (i : I) : (ν.prod μ) (E i) = ∫⁻ a, G i a ∂ν :=
    Measure.prod_apply (hE i)
  have hG (i : I) (a : Α) : G i a ≠ ⊤ := measure_ne_top μ _
  have hL (i : I) :
      (t i)^(-κ) * ((ν.prod μ) (E i)).toReal = ∫ a, (t i)^(-κ) * (G i a).toReal ∂ν := by
    rw [integral_const_mul, hfub, integral_toReal (hmG i).aemeasurable (ae_of_all _ fun a => (lt_top_iff_ne_top).2 (hG i a))]
  apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun i => (hL i).symm)
  let B (a : Α) := (2/x)^κ * ((drive (fun j => A j a) n)^κ +
      K*(RareExcursionComposition.prod (fun j => A j a) n)^κ)
  apply tendsto_integral_filter_of_dominated_convergence B
  · exact .of_forall fun i => (measurable_const.mul (hmG i).ennreal_toReal).aestronglyMeasurable
  · filter_upwards [htp] with i hi
    refine ae_of_all _ fun a => ?_
    have hD (m : ℕ) : 0 ≤ drive (fun j => A j a) m := by
      induction m with
      | zero => exact le_rfl
      | succ m ih => exact mul_nonneg (hA m a) (add_nonneg zero_le_one ih)
    have hQ : 0 ≤ RareExcursionComposition.prod (fun j => A j a) n :=
      prod_nonneg _ (fun j => hA j a) n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hi.le _) ENNReal.toReal_nonneg)]
    apply scaled_tail_affine_domination μ X (fun ω => forced (fun j => A j a) (t i) (t i*X ω) n)
      (t i) _ _ K κ x hi (hD n) hQ hK hk hx _ hcap
    filter_upwards [hX] with ω hω
    have H := forced_affine (fun j => A j a) (fun j => hA j a)
      (t := t i) (y := t i*X ω) hi.le (mul_nonneg hi.le hω) n
    convert H using 1; ring
  · exact (hdrive.add (hprod.const_mul K)).const_mul ((2/x)^κ)
  · exact ae_of_all _ fun a => fixed_word_tail μ X hX (fun j => A j a) (fun j => hA j a)
      n L t ht htp x κ C hx hk htail
end ExcursionMovingTail
