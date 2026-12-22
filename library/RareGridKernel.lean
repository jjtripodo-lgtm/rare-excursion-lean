module

public import RareLeCamQuantization
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace RareGridKernel

variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
 [Fintype ι] [MeasurableSingletonClass ι]

noncomputable def decode (μ : Measure Ω) (r : Ω → ι) : Kernel ι Ω :=
  Kernel.ofFunOfCountable fun i =>
    if μ {w | r w = i} = 0 then μ
    else (μ {w | r w = i})⁻¹ • μ.restrict {w | r w = i}

theorem decode_prob (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Ω → ι) (i : ι) :
    IsProbabilityMeasure (decode μ r i) := by
  constructor
  change (if μ {w | r w = i} = 0 then μ else
    (μ {w | r w = i})⁻¹ • μ.restrict {w | r w = i}) univ = 1
  split
  · exact measure_univ
  · rename_i h
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)

noncomputable def encode (r : Ω → ι) (hr : Measurable r) : Kernel Ω ι :=
  Kernel.deterministic r hr

theorem decode_real (μ : Measure Ω) (r : Ω → ι) (i : ι) (A : Set Ω)
    (hA : MeasurableSet A) [IsProbabilityMeasure μ] :
    (decode μ r i).real A = if μ.real {w | r w = i} = 0 then μ.real A
      else (∫ w in {w | r w = i}, A.indicator (fun _ => (1:ℝ)) w ∂μ) /
        μ.real {w | r w = i} := by
  change (if μ {w | r w = i} = 0 then μ else
    (μ {w | r w = i})⁻¹ • μ.restrict {w | r w = i}).real A = _
  by_cases h : μ {w | r w = i} = 0
  · simp [h,Measure.real]
  · have hh : μ.real {w | r w = i} ≠ 0 := by
      simpa [Measure.real,ENNReal.toReal_eq_zero_iff,measure_ne_top] using h
    rw [ite_eq_right h, ite_eq_right hh, integral_indicator hA]
    simp [Measure.real, Measure.restrict_apply hA, ENNReal.toReal_mul,
      ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]

/-- Simultaneous event bound (hence total-variation bound) for the same decoder. -/
theorem decoder_uniform_event_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Ω → ι) (hr : Measurable r) (f : Ω → ℝ) (hf : Integrable f μ)
    (c p : ι → ℝ) (A : Set Ω) (hA : MeasurableSet A) :
    |(∫ w in A, f w ∂μ) - ∑ i, p i * (decode μ r i).real A| ≤
      2*(∫ w, |f w-c (r w)| ∂μ) +
        ∑ i, |(∫ w in {w | r w = i}, f w ∂μ) - p i| := by
  let g : Ω → ℝ := A.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hA
  have hgb (w : Ω) : |g w| ≤ 1 := by
    by_cases hw : w ∈ A <;> simp [g,hw]
  have hfb : |μ.real A| ≤ 1 := by
    change |(μ A).toReal| ≤ 1
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by rw [ENNReal.ofReal_one, ← measure_univ (μ := μ)]; exact measure_mono (subset_univ A))
  have hh := RareLeCamQuantization.finite_grid_test_bound μ f g r c p (μ.real A)
    (fun i => hr (measurableSet_singleton i)) hf hg hgb hfb
  dsimp only at hh
  simp_rw [decode_real μ r _ A hA]
  change _ ≤ _ at hh
  have he : (fun w => f w*g w) = A.indicator f := by
    funext w
    by_cases hw : w ∈ A <;> simp [g,hw]
  rw [he, integral_indicator hA] at hh
  exact hh


open scoped ProbabilityTheory in
theorem decoded_event_real (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Ω → ι) (p : Measure ι) [IsProbabilityMeasure p] (A : Set Ω)
    (hA : MeasurableSet A) :
    ((decode μ r) ∘ₘ p).real A = ∑ i, p.real {i} * (decode μ r i).real A := by
  unfold Measure.real
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), lintegral_fintype,
    ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.toReal_mul, mul_comm]
  · intro i _
    let := decode_prob μ r i
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

open scoped ProbabilityTheory in
theorem decoded_law_event_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Ω → ι) (hr : Measurable r) (f : Ω → ℝ) (hf : Integrable f μ)
    (c : ι → ℝ) (p : Measure ι) [IsProbabilityMeasure p]
    (A : Set Ω) (hA : MeasurableSet A) :
    |(∫ w in A, f w ∂μ) - ((decode μ r) ∘ₘ p).real A| ≤
      2*(∫ w, |f w-c (r w)| ∂μ) +
        ∑ i, |(∫ w in {w | r w = i}, f w ∂μ) - p.real {i}| := by
  rw [decoded_event_real μ r p A hA]
  exact decoder_uniform_event_bound μ r hr f hf c (fun i => p.real {i}) A hA


open scoped ProbabilityTheory in
theorem encoded_decoded_event_bound {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (r : Ω → ι) (hr : Measurable r) (s : Ξ → ι) (hs : Measurable s)
    (f : Ω → ℝ) (hf : Integrable f μ) (c : ι → ℝ)
    (A : Set Ω) (hA : MeasurableSet A) :
    |(∫ w in A, f w ∂μ) - ((decode μ r) ∘ₘ (encode s hs ∘ₘ ν)).real A| ≤
      2*(∫ w, |f w-c (r w)| ∂μ) +
        ∑ i, |(∫ w in {w | r w = i}, f w ∂μ) - ν.real {w | s w = i}| := by
  unfold encode
  rw [Measure.deterministic_comp_eq_map hs]
  let : IsProbabilityMeasure (ν.map s) := ⟨by rw [Measure.map_apply hs MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hh := decoded_law_event_bound μ r hr f hf c (ν.map s) A hA
  have he (i : ι) : (ν.map s).real {i} = ν.real {w | s w = i} := by
    unfold Measure.real
    rw [Measure.map_apply hs (measurableSet_singleton i)]
    rfl
  simpa only [he] using hh

end RareGridKernel
