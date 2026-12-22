module

public import RareCanonicalBracketRisk
public import RareGaussianGridKernels
public import RareGridRisk
public import RareCompareRiskLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal BigOperators
namespace RarePhysicalFamilyApprox
open RareBlockBudgets RareRandomizedRiskTransfer RareFiniteCharacteristicGrid RareGaussianProductGrid
open RareSequenceComparison RareCompactExperiment RareVisibleCompactBridge
noncomputable section

set_option maxHeartbeats 850000 in
theorem canonical_bracket_limit_of_char {Y Ξ : Type*} [MeasurableSpace Y] [MeasurableSpace Ξ]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ)
    (mr : Measurable r) (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y,r y ∂μ)=1)
    (y₀ : Y) (n : ℝ → ℕ) {q H b c : ℝ} (hq : 0<q) (hq1 : q<1) (hH : 0<H)
    (hb : 0≤b) (hbc : b≤c) (hc : c≤H)
    (Q : Measure Ξ) [IsProbabilityMeasure Q] (g : Ξ → ℝ) (mg : Measurable g)
    (hchar : ∀ t : Grid 1,
      Tendsto (fun a : ℝ =>
        (∫ w, RareBlockCharacteristic.osc t.ofLp (fun _ : Fin 1 => b) (canonicalScore r q a w)
          ∂Measure.infinitePi (fun _ : ℕ => μ))^(n a/block a)) (𝓝[>] (0:ℝ))
        (𝓝 (charFun (Q.map (logGrid (fun _ : Fin 1 => g))) t))) :
    Tendsto (fun a => value (canonicalBlocks μ r q a n 0)
      (fun t : Icc b c => canonicalBlocks μ r q a n t)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ w, min 1 (Real.exp (g w)) ∂Q)) := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let F := 𝓝[>] (0:ℝ)
  have small : ∀ᶠ a in F, (block a:ℝ)*(H*a) ≤ 1/2 := by
    have ht : Tendsto (fun a : ℝ => (block a:ℝ)*(H*a)) F (𝓝 0) := by
      simpa only [mul_zero] using ((terminal.const_mul H).congr
        (fun a => show H*(a*(block a:ℝ))=(block a:ℝ)*(H*a) by ring))
    exact (ht.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))).mono (fun _ h => h.le)
  have hp : ∀ᶠ a in F, 0≤a := (show ∀ᶠ a in F, a ∈ Ioi (0:ℝ) from self_mem_nhdsWithin).mono
    fun _ h => h.le
  have hd : ∀ᶠ a in F, 0 < strip (2/(-Real.log q)) a := by
    filter_upwards [log_tends.eventually (eventually_ge_atTop 1)] with a hl
    exact Nat.ceil_pos.mpr (mul_pos (div_pos (by norm_num)
      (by linarith [Real.log_neg hq hq1])) (zero_lt_one.trans_le hl))
  let u (a : ℝ) (w : ℕ → Y) := retainedIncrement r (H*a) q (RareInteriorSchedule.interior q a) w
  let x (a : ℝ) (w : Fin (n a/block a) → ℕ → Y) := gridLogs (fun _ : Fin 1 => b/H) (u a) w
  let V := logGrid (fun _ : Fin 1 => g)
  have mU (a) : Measurable (u a) := retainedIncrement_measurable r mr _ _ _
  have mX (a) : Measurable (x a) := mGrid _ _ (mU a)
  have mV : Measurable V := measurable_logGrid _ (fun _ => mg)
  have hx (t : Grid 1) :
      Tendsto (fun a => charFun ((Measure.pi (fun _ : Fin (n a/block a) => P)).map (x a)) t) F
        (𝓝 (charFun (Q.map V) t)) := by
    apply (hchar t).congr'
    filter_upwards [] with a
    unfold x
    rw [charFun_grid P _ _ (mU a)]
    apply congrArg (fun y : ℂ => y^(n a/block a))
    apply integral_congr_ae
    filter_upwards [retainedIncrement_ae_block μ r mr hr ir h1 hq hq1 (H*a)
      (RareInteriorSchedule.interior q a)] with w hw
    change u a w = _ at hw
    rw [hw]
    have he : (b/H)*((H*a)*RareRawStationaryBlock.block ((1-q)/q) 0
        (RareInteriorSchedule.interior q a) (fun j => q*r (w j))) = b*canonicalScore r q a w := by
      unfold canonicalScore
      field_simp
    simp only [RareBlockCharacteristic.osc,RareBlockCharacteristic.phase,he]
  have hT : Tendsto (fun a => ∫ w, min 1 (Real.exp ((x a w).ofLp 0)) ∂
      Measure.pi (fun _ : Fin (n a/block a) => P)) F
      (𝓝 (∫ w, min 1 (Real.exp (g w)) ∂Q)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    apply eventually_of_seq
    intro a ha
    have hh := RareGridRisk.minimum_risk_limit
      (fun j => Measure.pi (fun _ : Fin (n (a j)/block (a j)) => P)) Q
      (fun j => x (a j)) V (fun j => mX (a j)) mV (fun t => (hx t).comp ha) 0
    exact (Metric.tendsto_nhds.1 hh ε hε)
  apply hT.congr'
  filter_upwards [hp,hd,small] with a ha had hs
  have FV := canonical_factor_prob_value μ r mr hr ir h1 y₀ n hq hq1 ha hH hb hbc hc had hs
  rw [FV.2]
  apply integral_congr_ae
  filter_upwards [] with w
  have hpos (i : Fin (n a/block a)) : 0 < 1+(b/H)*u a (w i) := by
    let d := strip (2/(-Real.log q)) a-1
    have he : d+1=strip (2/(-Real.log q)) a := by dsimp [d]; omega
    have hz := (stationaryVisibleFactor μ r mr hr ir h1 (mul_nonneg hH.le ha) hq hq1 (block a)
      d hs y₀).1 (w i)
    have hu : -(1/2:ℝ) ≤ u a (w i) := by simpa only [u,he,RareInteriorSchedule.interior] using hz
    have hb' : 0 ≤ b/H := div_nonneg hb hH.le
    have hb'' : b/H ≤ 1 := (div_le_one hH).2 (hbc.trans hc)
    nlinarith [mul_nonneg hb' (show 0 ≤ u a (w i)+1/2 by linarith)]
  exact congrArg (min 1) (grid_likelihood_prod (fun _ : Fin 1 => b/H) (u a) w 0 hpos)

end
end RarePhysicalFamilyApprox
