module

public import RareAncillaryExact
public import RareRawExperimentChain

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareSequenceComparison RareBlockBudgets RareGroupLikelihood RareAncillaryPadding

noncomputable def canonicalBlocks {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (r : Y → ℝ) (q a : ℝ) (n : ℝ → ℕ) (h : ℝ) :
    Measure (Fin (n a / block a) → ℕ → Y) :=
  Measure.pi (fun _ => (Measure.infinitePi (fun _ : ℕ => μ)).withDensity
    (fun w => ENNReal.ofReal (stationaryAffine r (h*a) q
      (Finset.range (block a - strip (2/(-Real.log q)) a)) w)))

-- Budget for exact split through dependent tape spaces and their measurable equivalence.
set_option maxHeartbeats 600000 in
theorem raw_from_exact_interior_product {Y T : Type*}
    [MeasurableSpace Y] [MeasurableSpace T]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ)
    (hr : ∀ y, 0≤r y) (h1 : (∫ y, r y ∂μ)=1)
    (y₀ : Y) {q H : ℝ} (n : ℝ → ℕ) (hq : 0<q) (hq1 : q<1)
    (Q : ℝ → Measure T) (hQ : ∀ h ∈ Icc 0 H, IsProbabilityMeasure (Q h))
    (hb₁ : ∀ δ > 0, compactStationaryComparison μ ν r q H n δ)
    (hb₂ : ∀ δ > 0, ∀ᶠ a in 𝓝[>] (0:ℝ),
      compare (canonicalBlocks μ r q a n) Q (Icc 0 H) δ) :
    ∀ δ > 0, ∀ᶠ a in 𝓝[>] (0:ℝ),
      compare (originalObservationLaw μ ν q a (n a)) Q (Icc 0 H) δ := by
  apply raw_from_stationary_limit μ ν r q H n hq.le hq1 Q hQ hb₁
  intro δ hδ
  have hlim : Tendsto (fun a : ℝ => H*((block a:ℝ)*a)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (RareBlockBudgets.terminal.const_mul H).congr (fun a => by ring)
  have hsmall := hlim.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  filter_upwards [hb₂ δ hδ, RareInteriorSchedule.geometry hq hq1, hsmall,
    RareBlockBudgets.log_tends.eventually (eventually_ge_atTop 1),
    self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a hc hg hs hl ha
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
  refine ⟨hB,H_P,stationaryInteriorReadout_measurable μ (n a) B D hB,?_⟩
  have hn := RareAncillaryExact.exact_ancillary P (canonicalBlocks μ r q a n) V e
    (Icc 0 H) hf he
  simpa only [zero_add] using compare_triangle P (canonicalBlocks μ r q a n) Q (Icc 0 H)
    H_P hf hQ hn hc

end RarePhysicalFamilyApprox
