module

public import RarePoissonPointSufficiency
public import RareRawHeavyCompensated

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareSequenceComparison RareGridComparison RareCutoffCompound

-- Bounded budget for compositional kernel types and observed density identities.
set_option maxHeartbeats 575000 in
theorem heavy_point_compare_from_shell_limit {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (q : ℝ) (n : ℝ → ℕ) (hq : 0≤q) (hq1 : q<1)
    {κ R H : ℝ} (hk1 : 1<κ) (hk2 : κ<2) (hR : 0<R)
    (g : ℝ → (ℕ → CountMarks ℝ) → ℝ)
    (ig : ∀ h ∈ Icc 0 H, Integrable (fun w => Real.exp (g h w)) (fullTape κ R))
    (ug : ∀ h ∈ Icc 0 H, (∫ w, Real.exp (g h w) ∂fullTape κ R)=1)
    (hw : ∀ h ∈ Icc 0 H, Tendsto
      (fun n => ∫ w, |Real.exp (shellCutoff κ R h n w)-Real.exp (g h w)| ∂fullTape κ R)
      atTop (𝓝 0))
    (ha : ∀ ε > 0, ∀ᶠ a in 𝓝[>] (0:ℝ),
      compare (originalObservationLaw μ ν q a (n a))
        (fun h => reweight (fullTape κ R) (fun w => Real.exp (g h w))) (Icc 0 H) ε) :
    ∃ L : ℝ → Measure ℝ → ℝ,
      (∀ h ∈ Icc 0 H, Measurable (L h)) ∧ (∀ h m, 0 ≤ L h m) ∧
      (∀ h ∈ Icc 0 H,
        (fun w => Real.exp (g h w)) =ᵐ[fullTape κ R] (L h ∘ shellPointProcess)) ∧
      ∀ δ > 0, ∀ᶠ a in 𝓝[>] (0:ℝ),
      compare (originalObservationLaw μ ν q a (n a))
        (fun h => reweight ((fullTape κ R).map shellPointProcess) (L h)) (Icc 0 H) δ := by
  let P := fullTape κ R
  let S (h : ℝ) := reweight P (fun w => Real.exp (g h w))
  obtain ⟨L,mL,hL,eL,he⟩ := exact_point_process_family hk1 hk2 hR g ig hw
  let T (h : ℝ) := reweight (P.map shellPointProcess) (L h)
  let : IsProbabilityMeasure P := fullTape_probability (zero_lt_one.trans hk1) hR
  have hS (h : ℝ) (hh : h ∈ Icc 0 H) : IsProbabilityMeasure (S h) :=
    reweight_prob P _ (ig h hh) (fun _ => (Real.exp_pos _).le) (ug h hh)
  have hT (h : ℝ) (hh : h ∈ Icc 0 H) : IsProbabilityMeasure (T h) := by
    let := hS h hh
    have ep : T h = (S h).map shellPointProcess := by
      unfold T reweight S
      rw [← RareDensityLift.map_density_comp ⟨measurable_shellPointProcess,rfl⟩ _
        (mL h hh).ennreal_ofReal]
      apply congrArg (Measure.map shellPointProcess)
      exact withDensity_congr_ae ((eL h hh).symm.fun_comp ENNReal.ofReal)
    rw [ep]
    exact (Measure.isProbabilityMeasure_map_iff measurable_shellPointProcess.aemeasurable).2 inferInstance
  refine ⟨L,mL,hL,eL,?_⟩
  intro δ hδ
  have hlim : Tendsto (fun a : ℝ => H*a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h0.const_mul H
  filter_upwards [ha δ hδ, hlim.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),
    self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a hc hb haa
  have hw₀ (h : ℝ) (hh : h ∈ Icc 0 H) :
      IsProbabilityMeasure (originalObservationLaw μ ν q a (n a) h) := by
    exact originalObservationLaw_probability _ _ _ hq hq1 (mul_nonneg hh.1 haa.le)
      ((mul_le_mul_of_nonneg_right hh.2 haa.le).trans hb.le)
  simpa only [add_zero] using compare_triangle _ S T _ hw₀ hS hT hc he

end RarePhysicalFamilyApprox
