module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.InnerProductSpace.Subspace

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace ENNReal Topology BigOperators

namespace RareL2Series

theorem orthogonal_summable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v : ℕ → E) (hv : Pairwise (fun i j => inner ℝ (v i) (v j) = 0))
    (hs : Summable (fun i => ‖v i‖^2)) : Summable v := by
  let S (i : ℕ) : Submodule ℝ E := ℝ ∙ v i
  let u (i : ℕ) : S i := ⟨v i, Submodule.mem_span_singleton_self _⟩
  have hS : OrthogonalFamily ℝ (fun i => S i) (fun i => (S i).subtypeₗᵢ) := by
    apply OrthogonalFamily.of_pairwise
    intro i j hij x hxi y hxj
    obtain ⟨i₀,hi₀⟩ := Submodule.mem_span_singleton.mp hxi
    obtain ⟨j₀,hj₀⟩ := Submodule.mem_span_singleton.mp hxj
    rw [← hi₀, ← hj₀, inner_smul_left, inner_smul_right, hv hij.symm]
    simp
  exact (hS.summable_iff_norm_sq_summable u).mpr hs

theorem inner_toLp_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x h1 h2
  simp [h1,h2,mul_comm]

theorem norm_toLp_sq_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, (f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,inner_toLp_eq]
  simp only [pow_two]

theorem centered_summable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hI : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hc : ∀ i, ∫ w, X i w ∂μ = 0)
    (hS : Summable (fun i => ∫ w, (X i w)^2 ∂μ)) :
    Summable (fun i => (hX i).toLp (X i)) := by
  apply orthogonal_summable
  · intro i j hij
    rw [inner_toLp_eq]
    have h := (hI hij).integral_mul_eq_mul_integral (hX i).aestronglyMeasurable
      (hX j).aestronglyMeasurable
    simpa [hc i,hc j] using h
  · simp_rw [norm_toLp_sq_eq]
    exact hS

theorem centered_partial_sums {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hI : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hc : ∀ i, ∫ w, X i w ∂μ = 0)
    (hS : Summable (fun i => ∫ w, (X i w)^2 ∂μ)) :
    ∃ Y : Lp ℝ 2 μ,
      HasSum (fun i => (hX i).toLp (X i)) Y ∧
      Tendsto (fun n => ∑ i ∈ Finset.range n, (hX i).toLp (X i)) atTop (𝓝 Y) := by
  let Z := fun i => (hX i).toLp (X i)
  have h := (centered_summable μ X hX hI hc hS).hasSum
  exact ⟨∑' i, Z i, h, h.tendsto_sum_nat⟩

theorem coordWeight_memLp {S : ℕ → Type*} [∀ i, MeasurableSpace (S i)]
    (P : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (P i)]
    (X : ∀ i, S i → ℝ) (hX : ∀ i, MemLp (X i) 2 (P i)) (i : ℕ) :
    MemLp (fun w : ∀ i, S i => X i (w i)) 2 (Measure.infinitePi P) := by
  have hm : MeasurePreserving (fun w : ∀ i, S i => w i) (Measure.infinitePi P) (P i) :=
    ⟨measurable_pi_apply i, Measure.infinitePi_map_eval P i⟩
  exact (hX i).comp_measurePreserving hm

/-- Actual product probability space, arbitrary coordinate sample types, and
only summable coordinate variances. No almost-sure convergence is asserted. -/
theorem infinitePi_centered_L2 {S : ℕ → Type*} [∀ i, MeasurableSpace (S i)]
    (P : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (P i)]
    (X : ∀ i, S i → ℝ) (mX : ∀ i, Measurable (X i))
    (hX : ∀ i, MemLp (X i) 2 (P i))
    (hc : ∀ i, ∫ w, X i w ∂(P i) = 0)
    (hS : Summable (fun i => ∫ w, (X i w)^2 ∂(P i))) :
    let ν := Measure.infinitePi P
    let y (i : ℕ) := (coordWeight_memLp P X hX i).toLp (fun w => X i (w i))
    ∃ Y : Lp ℝ 2 ν, HasSum y Y ∧
      Tendsto (fun n => ∑ i ∈ Finset.range n, y i) atTop (𝓝 Y) := by
  dsimp only
  apply centered_partial_sums
  · intro i j hij
    exact (iIndepFun_infinitePi (P := P) (X := X) mX).indepFun hij
  · intro i
    have hs := integral_map (μ := Measure.infinitePi P) (measurable_pi_apply i).aemeasurable
      (mX i).aestronglyMeasurable
    rw [Measure.infinitePi_map_eval] at hs
    exact hs.symm.trans (hc i)
  · convert hS using 1
    funext i
    have hs := integral_map (μ := Measure.infinitePi P) (measurable_pi_apply i).aemeasurable
      ((mX i).pow_const (2:ℕ)).aestronglyMeasurable
    rw [Measure.infinitePi_map_eval] at hs
    exact hs.symm
end RareL2Series
