module

public import RareRawFromCanonicalBlocks
public import RareRetainedRootArray
public import Mathlib.Topology.Order.IsLUB

@[expose] public section

open Filter Set
open scoped Topology
namespace RareBoundedExposure

theorem bounded_exposure_of_convergent (ρ : ℝ → ℝ)
    (hρ : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 0))
    (hp : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < ρ a)
    (P : ℝ → ℕ → Prop)
    (h : ∀ (n : ℝ → ℕ) (τ : ℝ), 0 ≤ τ →
      Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ) →
      ∀ᶠ a in 𝓝[>] (0:ℝ), P a (n a))
    (n : ℝ → ℕ) (M : ℝ)
    (hM : ∀ᶠ a in 𝓝[>] (0:ℝ), (n a:ℝ)*ρ a ≤ M) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), P a (n a) := by
  classical
  by_contra H
  let T : Set ℝ := {a | 0<a ∧ 0<ρ a ∧ (n a:ℝ)*ρ a ≤ M ∧ ¬ P a (n a)}
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hb : ∃ᶠ a in 𝓝[>] (0:ℝ), a ∈ T :=
    ((show ∃ᶠ a in 𝓝[>] (0:ℝ), ¬ P a (n a) from not_eventually.1 H).and_eventually
      (hpos.and (hp.and hM))).mono
      (fun _ ⟨hbad,ha,hpa,hMa⟩ => ⟨ha,hpa,hMa,hbad⟩)
  have hnear (x : ℝ) (hx : 0 < x) : ∃ a ∈ T, a < x :=
    (hb.and_eventually ((eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds)).exists
  have hglb : IsGLB T 0 := by
    refine ⟨fun a ha => ha.1.le,fun x hx => le_of_not_gt (fun hx0 => ?_)⟩
    obtain ⟨a,ha,hax⟩ := hnear x hx0
    exact hax.not_ge (hx ha)
  obtain ⟨u, hu, hu0, hul, huT⟩ := hglb.exists_seq_strictAnti_tendsto_of_notMem
    (by simp [T]) (by obtain ⟨a,ha,_⟩ := hnear 1 zero_lt_one; exact ⟨a,ha⟩)
  let E (a : ℝ) := (n a:ℝ)*ρ a
  have hx (j : ℕ) : E (u j) ∈ Icc 0 M :=
    ⟨mul_nonneg (Nat.cast_nonneg _) (huT j).2.1.le,(huT j).2.2.1⟩
  obtain ⟨τ,hτ,φ,hφ,hEl⟩ := isCompact_Icc.tendsto_subseq hx
  let v := u ∘ φ
  have hv : StrictAnti v := hu.comp_strictMono hφ
  have hv0 (j : ℕ) : 0 < v j := hu0 _
  have hvl : Tendsto v atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hul.comp hφ.tendsto_atTop,Eventually.of_forall hv0⟩
  let m (a : ℝ) := if a ∈ range v then n a else ⌊τ/ρ a⌋₊
  have hmot (ε : ℝ) (hε : 0<ε) :
      ∀ᶠ a in 𝓝[>] (0:ℝ), dist ((m a:ℝ)*ρ a) τ < ε := by
    have he := hEl.eventually (Metric.ball_mem_nhds τ hε)
    obtain ⟨j,hj⟩ := eventually_atTop.1 he
    filter_upwards [hp,hρ.eventually (Iio_mem_nhds hε),
      (eventually_lt_nhds (hv0 j)).filter_mono nhdsWithin_le_nhds] with a hpa hra hva
    by_cases Hm : a ∈ range v
    · obtain ⟨i,rfl⟩ := Hm
      have hji : j ≤ i := le_of_not_gt (fun hij => hva.not_ge (hv hij).le)
      rw [show m (v i)=n (v i) from ite_eq_left (mem_range_self i)]
      exact hj i hji
    · rw [show m a = ⌊τ/ρ a⌋₊ from ite_eq_right Hm,Real.dist_eq]
      have h1 : (⌊τ/ρ a⌋₊:ℝ)*ρ a ≤ τ :=
        (le_div_iff₀ hpa).1 (Nat.floor_le (div_nonneg hτ.1 hpa.le))
      have h2 : τ < (⌊τ/ρ a⌋₊:ℝ)*ρ a + ρ a := by
        have he' := (div_lt_iff₀ hpa).1 (Nat.lt_floor_add_one (τ/ρ a))
        linarith only [he',show ((⌊τ/ρ a⌋₊:ℝ)+1)*ρ a = (⌊τ/ρ a⌋₊:ℝ)*ρ a + ρ a by ring]
      rw [abs_of_nonpos (sub_nonpos.mpr h1)]
      linarith only [h2,hra]
  have hT : Tendsto (fun a => (m a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ) :=
    Metric.tendsto_nhds.2 hmot
  have : ∀ᶠ j in atTop, P (v j) (m (v j)) := hvl.eventually (h m τ hτ.1 hT)
  obtain ⟨i,hi⟩ := this.exists
  have e : m (v i) = n (v i) := ite_eq_left (mem_range_self i)
  rw [e] at hi
  exact (huT (φ i)).2.2.2 hi

end RareBoundedExposure

namespace RarePhysicalFamilyApprox
open RareBoundedExposure RareStationaryCharacteristicProduct
open RareStationaryStripBounds RareSequenceComparison RareBlockBudgets RareGroupLikelihood RareAncillaryPadding
open MeasureTheory ProbabilityTheory
open scoped ENNReal

open RareRawRN RareWordCoordinates RareExperimentTriangle
open scoped ProbabilityTheory

def stationarityAt {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (q H : ℝ)
    (a : ℝ) (N : ℕ) (δ : ℝ) : Prop :=
     ∃ hb : 0 < block a,
      ∀ t ∈ Icc 0 H,
        let D := strip (2/(-Real.log q)) a
        let P := (observedWord (transition (t*a) q) μ ν (stationary (t*a) q) N).map
          (wordEquiv N)
        let Q := stationaryInteriorLaw μ r (t*a) q N (block a) D hb
        (∀ S : Set (Fin N → Y), MeasurableSet S →
          |P.real S -
            (Q.map (stationaryInteriorReadout N (block a) D hb)).real S| ≤ δ) ∧
        (∀ S : Set (ScheduleG N (block a) D → ℕ → Y), MeasurableSet S →
          |(scheduledPaddingKernel μ N (block a) D hb ∘ₘ P).real S -
            Q.real S| ≤ δ)


theorem original_regular_bounded_block_comparison {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) (n : ℝ → ℕ) {q H M : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0≤H)
    (hi₂ : Integrable (fun y => (q*r y)^2) μ) (hm₂ : (∫ y, (q*r y)^2 ∂μ)<1)
    (hT : ∀ᶠ a in 𝓝[>] (0:ℝ), (n a:ℝ)*a^2 ≤ M)
    {δ : ℝ} (hδ : 0 < δ) : compactStationaryComparison μ ν r q H n δ := by
  change ∀ᶠ a in 𝓝[>] (0:ℝ), stationarityAt μ ν r q H a (n a) δ
  apply bounded_exposure_of_convergent (fun a => a^2)
    (by
      have ht : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [← pow_two, zero_pow (by norm_num : 2 ≠ 0)] using ht.mul ht)
    ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0<a from self_mem_nhdsWithin).mono (fun _ ha => sq_pos_of_pos ha))
    (fun a N => stationarityAt μ ν r q H a N δ) _ n M hT
  intro m τ _ hτ
  exact original_regular_compact_block_comparison μ ν r mr ir hr h1 hν y₀ m hq hq1 hH hi₂ hm₂ hτ hδ

theorem root_exposure_positive {k : ℝ} :
    ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < (if k=2 then RareCriticalInnovation.ρ a else a^k) := by
  by_cases hk : k=2
  · simpa only [ite_eq_left hk] using critical_scale_positive
  · simp only [ite_eq_right hk]
    exact (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0<a from self_mem_nhdsWithin).mono
      (fun _ ha => Real.rpow_pos_of_pos ha _)

theorem root_exposure_tends_zero {k : ℝ} (hk1 : 1<k) :
    Tendsto (fun a : ℝ => if k=2 then RareCriticalInnovation.ρ a else a^k)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  by_cases hk : k=2
  · simp only [ite_eq_left hk]
    have hh := RareBlockBudgets.power_log (r := 2) (by norm_num) 1
    convert hh using 1
    funext a
    simp [RareCriticalInnovation.ρ,RareBlockBudgets.ℓ]
  · simp only [ite_eq_right hk]
    simpa only [Real.zero_rpow (by linarith : k ≠ 0)] using
      ((Real.continuousAt_rpow_const 0 k (Or.inr (by linarith))).tendsto.mono_left nhdsWithin_le_nhds)

theorem original_root_bounded_block_comparison {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) (n : ℝ → ℕ) {q H k M : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0≤H) (hk1 : 1<k) (hk2 : k≤2)
    (hne : ¬ (fun w => multiplier q r 0 w) =ᵐ[Measure.infinitePi (fun _ : ℕ => μ)] fun _ => (1:ℝ))
    (hkI : Integrable (fun w => (multiplier q r 0 w)^k) (Measure.infinitePi (fun _ : ℕ => μ)))
    (hroot : (∫ w, (multiplier q r 0 w)^k ∂Measure.infinitePi (fun _ : ℕ => μ))=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ),
      0 < multiplier q r 0 w → Real.log (multiplier q r 0 w) ∈ AddSubgroup.zmultiples b))
    (hT : ∀ᶠ a in 𝓝[>] (0:ℝ), (n a:ℝ)*(if k=2 then RareCriticalInnovation.ρ a else a^k) ≤ M)
    {δ : ℝ} (hδ : 0 < δ) : compactStationaryComparison μ ν r q H n δ := by
  change ∀ᶠ a in 𝓝[>] (0:ℝ), stationarityAt μ ν r q H a (n a) δ
  apply bounded_exposure_of_convergent _ (root_exposure_tends_zero hk1)
    (root_exposure_positive (k := k)) (fun a N => stationarityAt μ ν r q H a N δ) _ n M hT
  intro m τ _ hτ
  exact original_root_compact_block_comparison μ ν r mr ir hr h1 hν y₀ m hq hq1 hH
    hk1 hk2 hne hkI hroot hna hτ hδ

-- Bounded budget for assembling the exact ancillary split and physical kernels.
set_option maxHeartbeats 700000 in
theorem original_to_canonical_of_compact {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ)
    (hr : ∀ y, 0≤r y) (h1 : (∫ y, r y ∂μ)=1)
    (y₀ : Y) {q H : ℝ} (n : ℝ → ℕ) (hq : 0<q) (hq1 : q<1)
    {δ : ℝ} (hδ : 0 < δ) (hb₁ : ∀ ε > 0, compactStationaryComparison μ ν r q H n ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ),
      compare (originalObservationLaw μ ν q a (n a)) (canonicalBlocks μ r q a n) (Icc 0 H) δ := by
  have hα : Tendsto (fun a : ℝ => H*a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0)).const_mul H
  have hlim : Tendsto (fun a : ℝ => H*((block a:ℝ)*a)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (RareBlockBudgets.terminal.const_mul H).congr (fun a => by ring)
  have hsmall := hlim.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  filter_upwards [hb₁ δ hδ, RareInteriorSchedule.geometry hq hq1, hsmall,hα.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),
    RareBlockBudgets.log_tends.eventually (eventually_ge_atTop 1),
    self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a hc hg hs ha3 hl ha
  let B := block a
  let D := strip (2/(-Real.log q)) a
  have hB : 0 < B := hg.1
  have hDp : 0 < D := Nat.ceil_pos.mpr (mul_pos
    (div_pos (by norm_num) (by linarith [Real.log_neg hq hq1])) (zero_lt_one.trans_le hl))
  let d := D-1
  have hd : d+1 = D := by dsimp [d]; omega
  have hD : d+1 ≤ B := by rw [hd]; omega
  let P h := stationaryInteriorLaw μ r (h*a) q (n a) B D hB
  let U := Measure.infinitePi (fun _ : ℕ => μ)
  let V := Measure.pi (fun _ : {i : ScheduleG (n a) B D // ¬completeLabel i} => U)
  let e := scheduleTapeSplit Y (n a) B D
  have hlaw (h : ℝ) (hh : h ∈ Icc 0 H) :=
    stationaryScheduleSplit_exact μ r mr hr ir h1 (mul_nonneg hh.1 ha.le) hq hq1
      (n a) B d hB hD
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh.2 ha.le)
        (Nat.cast_nonneg B)).trans
        (by convert hs.le using 1; ring)) y₀
  have hf (h : ℝ) (hh : h ∈ Icc 0 H) :
      IsProbabilityMeasure (canonicalBlocks μ r q a n h) := by
    have hp := (stationary_schedule_factors μ r mr hr ir h1
      (mul_nonneg hh.1 ha.le) hq hq1 (n a) B d hB hD
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh.2 ha.le)
        (Nat.cast_nonneg B)).trans
        (by convert hs.le using 1; ring)) y₀).1
    rw [hd] at hp
    unfold canonicalBlocks
    exact Measure.pi.instIsProbabilityMeasure _
  have he (h : ℝ) (hh : h ∈ Icc 0 H) : (P h).map e = (canonicalBlocks μ r q a n h).prod V := by
    have hm := (hlaw h hh).map_eq
    rwa [hd] at hm
  have H_P (h : ℝ) (hh : h ∈ Icc 0 H) : IsProbabilityMeasure (P h) := by
    let := hf h hh
    apply (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).1
    rw [he h hh]
    infer_instance
  obtain ⟨_,HB⟩ := hc
  have hM := stationaryInteriorReadout_measurable μ (n a) B D hB
  let L := Kernel.deterministic (@stationaryInteriorReadout Y (n a) (block a) D hB) hM
  let K := scheduledPaddingKernel μ (n a) (block a) D hB
  have hK : IsMarkovKernel K := schedule_padding_markov μ (n a) (block a) D hB
  have hL : IsMarkovKernel L := inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ hM))
  have hO (h : ℝ) (hh : h ∈ Icc 0 H) :
      IsProbabilityMeasure (originalObservationLaw μ ν q a (n a) h) :=
    originalObservationLaw_probability _ _ _ hq.le hq1 (mul_nonneg hh.1 ha.le)
      ((mul_le_mul_of_nonneg_right hh.2 ha.le).trans ha3.le)
  have pre : compare (originalObservationLaw μ ν q a (n a)) P (Icc 0 H) δ := by
    refine ⟨K,L,hK,hL,fun h hh => ⟨(HB h hh).2,?_⟩⟩
    intro S hS
    change |(Kernel.deterministic _ hM ∘ₘ P h).real S -
      (originalObservationLaw μ ν q a (n a) h).real S| ≤ _
    rw [Measure.deterministic_comp_eq_map hM,abs_sub_comm]
    exact (HB h hh).1 S hS


  have hn := RareAncillaryExact.exact_ancillary P (canonicalBlocks μ r q a n) V e
    (Icc 0 H) hf he
  simpa only [add_zero] using compare_triangle _ P (canonicalBlocks μ r q a n) (Icc 0 H)
    hO H_P hf pre hn

theorem original_regular_bounded_canonical_comparison {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) (n : ℝ → ℕ) {q H M : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0≤H)
    (hi₂ : Integrable (fun y => (q*r y)^2) μ) (hm₂ : (∫ y, (q*r y)^2 ∂μ)<1)
    (hT : ∀ᶠ a in 𝓝[>] (0:ℝ), (n a:ℝ)*a^2 ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ),
      compare (originalObservationLaw μ ν q a (n a)) (canonicalBlocks μ r q a n) (Icc 0 H) δ :=
  original_to_canonical_of_compact μ ν r mr ir hr h1 y₀ n hq hq1 hδ
    (fun _ hε => original_regular_bounded_block_comparison μ ν r mr ir hr h1 hν y₀ n
      hq hq1 hH hi₂ hm₂ hT hε)


theorem original_root_bounded_canonical_comparison {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) (n : ℝ → ℕ) {q H k M : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0≤H) (hk1 : 1<k) (hk2 : k≤2)
    (hne : ¬ (fun w => multiplier q r 0 w) =ᵐ[Measure.infinitePi (fun _ : ℕ => μ)] fun _ => (1:ℝ))
    (hkI : Integrable (fun w => (multiplier q r 0 w)^k) (Measure.infinitePi (fun _ : ℕ => μ)))
    (hroot : (∫ w, (multiplier q r 0 w)^k ∂Measure.infinitePi (fun _ : ℕ => μ))=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ),
      0 < multiplier q r 0 w → Real.log (multiplier q r 0 w) ∈ AddSubgroup.zmultiples b))
    (hT : ∀ᶠ a in 𝓝[>] (0:ℝ), (n a:ℝ)*(if k=2 then RareCriticalInnovation.ρ a else a^k) ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ),
      compare (originalObservationLaw μ ν q a (n a)) (canonicalBlocks μ r q a n) (Icc 0 H) δ :=
  original_to_canonical_of_compact μ ν r mr ir hr h1 y₀ n hq hq1 hδ
    (fun _ hε => original_root_bounded_block_comparison μ ν r mr ir hr h1 hν y₀ n
      hq hq1 hH hk1 hk2 hne hkI hroot hna hT hε)



end RarePhysicalFamilyApprox
