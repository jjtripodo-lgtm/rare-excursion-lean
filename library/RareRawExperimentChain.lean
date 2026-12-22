module

public import RareRawUniformParameters
public import RareSequenceComparison

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareRawRN RareRawPathLaw RareWordCoordinates RareBlockBudgets
open RareExperimentTriangle RareSequenceComparison

noncomputable def originalObservationLaw {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) (q a : ℝ) (N : ℕ) (h : ℝ) : Measure (Fin N → Y) :=
  (observedWord (transition (h*a) q) μ ν (stationary (h*a) q) N).map (wordEquiv N)

theorem originalObservationLaw_probability {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q a h : ℝ} (N : ℕ) (hq : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ h*a) (ha1 : h*a ≤ 1) :
    IsProbabilityMeasure (originalObservationLaw μ ν q a N h) := by
  let := geometric_hmm_probability (h*a) q μ ν ha ha1 hq hq1 N
  exact (Measure.isProbabilityMeasure_map_iff (wordEquiv N).measurable.aemeasurable).2 inferInstance

theorem raw_from_stationary_limit {Y T : Type*} [MeasurableSpace Y] [MeasurableSpace T]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (q H : ℝ) (n : ℝ → ℕ)
    (hq : 0 ≤ q) (hq1 : q < 1)
    (Q : ℝ → Measure T)
    (hQ : ∀ h ∈ Icc 0 H, IsProbabilityMeasure (Q h))
    (hb₁ : ∀ δ > 0, compactStationaryComparison μ ν r q H n δ)
    (hb₂ : ∀ δ > 0, ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ hb : 0 < block a,
      let D := strip (2/(-Real.log q)) a
      let P h := stationaryInteriorLaw μ r (h*a) q (n a) (block a) D hb
      (∀ h ∈ Icc 0 H, IsProbabilityMeasure (P h)) ∧
      Measurable (@stationaryInteriorReadout Y (n a) (block a) D hb) ∧
      compare P Q (Icc 0 H) δ) :
    ∀ δ > 0, ∀ᶠ a in 𝓝[>] (0:ℝ),
      compare (originalObservationLaw μ ν q a (n a)) Q (Icc 0 H) δ := by
  intro δ hδ
  have hs : 0 < δ / 2 := half_pos hδ
  have hα : Tendsto (fun a : ℝ => H*a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0)).const_mul H
  filter_upwards [hb₁ (δ/2) hs, hb₂ (δ/2) hs,
    hα.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),
    self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with a ha₁ ha₂ ha₃ ha₄
  obtain ⟨hb,Hp,hM,HC⟩ := ha₂
  obtain ⟨_,HB⟩ := ha₁
  let D := strip (2/(-Real.log q)) a
  let P h := stationaryInteriorLaw μ r (h*a) q (n a) (block a) D hb
  let L := Kernel.deterministic (@stationaryInteriorReadout Y (n a) (block a) D hb) hM
  let K := scheduledPaddingKernel μ (n a) (block a) D hb
  have hK : IsMarkovKernel K := schedule_padding_markov μ (n a) (block a) D hb
  have hL : IsMarkovKernel L := inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ hM))
  have hO (h : ℝ) (hh : h ∈ Icc 0 H) :
      IsProbabilityMeasure (originalObservationLaw μ ν q a (n a) h) :=
    originalObservationLaw_probability _ _ _ hq hq1 (mul_nonneg hh.1 ha₄.le)
      ((mul_le_mul_of_nonneg_right hh.2 ha₄.le).trans ha₃.le)
  have pre : compare (originalObservationLaw μ ν q a (n a)) P (Icc 0 H) (δ/2) := by
    refine ⟨K,L,hK,hL,fun h hh => ⟨(HB h hh).2,?_⟩⟩
    intro S hS
    change |(Kernel.deterministic _ hM ∘ₘ P h).real S -
      (originalObservationLaw μ ν q a (n a) h).real S| ≤ _
    rw [Measure.deterministic_comp_eq_map hM,abs_sub_comm]
    exact (HB h hh).1 S hS
  simpa only [add_halves] using
    compare_triangle _ P Q (Icc 0 H) hO Hp hQ pre HC

end RarePhysicalFamilyApprox
