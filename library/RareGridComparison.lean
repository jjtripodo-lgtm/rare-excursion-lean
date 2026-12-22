module

public import RareGridKernel
public import RareLeCamCounts

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory
namespace RareGridComparison

noncomputable def reweight {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun x => ENNReal.ofReal (f x))

theorem reweight_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ)
    (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) (h1 : ∫ x, f x ∂μ = 1) :
    IsProbabilityMeasure (reweight μ f) := by
  constructor
  rw [reweight,withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf (.of_forall hn),h1,ENNReal.ofReal_one]

theorem reweight_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ)
    (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) (S : Set Ω) (hS : MeasurableSet S) :
    (reweight μ f).real S = ∫ x in S, f x ∂μ := by
  rw [Measure.real,reweight,withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (.of_forall hn),
    ENNReal.toReal_ofReal (integral_nonneg hn)]

variable {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace ι]
  [Fintype ι] [MeasurableSingletonClass ι]

noncomputable def transport (ν : Measure Ξ) (s : Ξ → ι)
    (r : Ω → ι) (hr : Measurable r) : Kernel Ω Ξ :=
  RareGridKernel.decode ν s ∘ₖ RareGridKernel.encode r hr

theorem markov_transport (ν : Measure Ξ) [IsProbabilityMeasure ν] (s : Ξ → ι)
    (r : Ω → ι) (hr : Measurable r) : IsMarkovKernel (transport ν s r hr) := by
  let : IsMarkovKernel (RareGridKernel.decode ν s) := ⟨RareGridKernel.decode_prob ν s⟩
  let : IsMarkovKernel (RareGridKernel.encode r hr) := by unfold RareGridKernel.encode; infer_instance
  unfold transport
  infer_instance

theorem transport_event (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (r : Ω → ι) (hr : Measurable r)
    (s : Ξ → ι) (hs : Measurable s)
    (f : Ω → ℝ) (g : Ξ → ℝ) (hf : Integrable f μ) (hg : Integrable g ν)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x) (hf1 : ∫ x, f x ∂μ = 1)
    (c : ι → ℝ) (A : Set Ξ) (hA : MeasurableSet A) :
    |(reweight ν g).real A - (transport ν s r hr ∘ₘ reweight μ f).real A| ≤
      2*(∫ w, |g w-c (s w)| ∂ν) +
        ∑ i, |(∫ w in {w | s w = i}, g w ∂ν) - ∫ w in {w | r w = i}, f w ∂μ| := by
  let : IsProbabilityMeasure (reweight μ f) := reweight_prob μ f hf hfn hf1
  rw [reweight_real ν g hg hgn A hA, transport, ← Measure.comp_assoc]
  have h := RareGridKernel.encoded_decoded_event_bound ν (reweight μ f) s hs r hr g hg c A hA
  have hrw (i : ι) : (reweight μ f).real {w | r w = i} = ∫ w in {w | r w = i}, f w ∂μ :=
    reweight_real μ f hf hfn _ (hr (measurableSet_singleton i))
  simpa only [hrw] using h


theorem eventual_transport {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ξ ι J : Type*} [MeasurableSpace Ξ] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype ι] [DecidableEq ι] [Finite J]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (r : ∀ n, Ω n → ι) (s : Ξ → ι) (o : ι)
    (hr : ∀ n, Measurable (r n)) (hs : Measurable s)
    (f : ∀ n, J → Ω n → ℝ) (g : J → Ξ → ℝ)
    (hf : ∀ n j, Integrable (f n j) (μ n)) (hg : ∀ j, Integrable (g j) ν)
    (hfn : ∀ n j x, 0 ≤ f n j x) (hgn : ∀ j x, 0 ≤ g j x)
    (hf₁ : ∀ n j, (∫ x, f n j x ∂(μ n)) = 1) (hg₁ : ∀ j, (∫ x, g j x ∂ν) = 1)
    (c : J → ι → ℝ) (hco : ∀ j, c j o = 0) (ε : ℝ) (hε : 0 < ε)
    (hcf : ∀ᶠ n in atTop, ∀ j x, r n x ≠ o → |f n j x-c j (r n x)| ≤ ε)
    (hcg : ∀ j x, s x ≠ o → |g j x-c j (s x)| ≤ ε)
    (hfO : ∀ᶠ n in atTop, ∀ j, (∫ x in {x | r n x = o}, f n j x ∂(μ n)) ≤ ε)
    (hgO : ∀ j, (∫ x in {x | s x = o}, g j x ∂ν) ≤ ε)
    (hMass : ∀ i ≠ o, Tendsto (fun n => (μ n).real {x | r n x = i}) atTop
      (𝓝 (ν.real {x | s x = i}))) :
    ∀ᶠ n in atTop, ∀ j,
      (∀ A : Set Ξ, MeasurableSet A →
        |(reweight ν (g j)).real A -
         (transport ν s (r n) (hr n) ∘ₘ reweight (μ n) (f n j)).real A| ≤ 9*ε) ∧
      (∀ A : Set (Ω n), MeasurableSet A →
        |(reweight (μ n) (f n j)).real A -
         (transport (μ n) (r n) s hs ∘ₘ reweight ν (g j)).real A| ≤ 9*ε) := by
  let I := (Finset.univ : Finset ι).erase o
  let W := fun j n => ∑ i ∈ I, |c j i| * |(μ n).real {x | r n x = i}-ν.real {x | s x = i}|
  have hW (j : J) : Tendsto (W j) atTop (𝓝 0) := by
    dsimp [W]
    have HH (i : ι) (hi : i ∈ I) :
        Tendsto (fun n => |c j i| * |(μ n).real {x | r n x = i}-ν.real {x | s x = i}|)
          atTop (𝓝 (0 : ℝ)) := by
      have h := (hMass i (Finset.mem_erase.1 hi).1).sub
        (tendsto_const_nhds (x := ν.real {x | s x = i}))
      simpa only [sub_self, abs_zero, mul_zero] using
        (tendsto_const_nhds (x := |c j i|)).mul h.abs
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum I HH
  have hEW : ∀ᶠ n in atTop, ∀ j, W j n ≤ ε/2 := by
    rw [Filter.eventually_all]
    intro j
    exact ((tendsto_order.1 (hW j)).2 _ (by linarith)).mono fun _ h => le_of_lt h
  filter_upwards [hcf, hfO, hEW] with n hCF hOF hCW
  let hr' (i : ι) : MeasurableSet {x | r n x = i} := hr n (measurableSet_singleton i)
  let hs' (i : ι) : MeasurableSet {x | s x = i} := hs (measurableSet_singleton i)
  intro j
  have hDiff := RareLeCamQuantization.weighted_cell_count_bound (μ n) ν (r n) s o hr' hs'
      (f n j) (g j) (hf n j) (hg j) (hf₁ n j) (hg₁ j) (c j) ε hε.le (hCF j) (hcg j)
  change _ ≤ 4*ε + 2*W j n at hDiff
  have hErrF := RareLeCamQuantization.finite_quantizer_error (μ n) (r n) o hr'
    (f n j) (hf n j) (hfn n j) (c j) (hco j) ε hε.le (hCF j)
  have hErrG := RareLeCamQuantization.finite_quantizer_error ν s o hs'
    (g j) (hg j) (hgn j) (c j) (hco j) ε hε.le (hcg j)
  constructor
  · intro A hA
    have h := transport_event (μ n) ν (r n) (hr n) s hs
      (f n j) (g j) (hf n j) (hg j) (hfn n j) (hgn j) (hf₁ n j) (c j) A hA
    simp_rw [abs_sub_comm (∫ w in {w | s w = _}, g j w ∂ν)] at h
    exact h.trans (by linarith [hCW j, hgO j])
  · intro A hA
    exact (transport_event ν (μ n) s hs (r n) (hr n)
      (g j) (f n j) (hg j) (hf n j) (hgn j) (hfn n j) (hg₁ j) (c j) A hA).trans
      (by linarith [hCW j, hOF j])

end RareGridComparison
