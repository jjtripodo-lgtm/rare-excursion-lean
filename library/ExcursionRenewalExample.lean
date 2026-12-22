module

public import ExcursionRenewalCoefficient
public import ExcursionHavretLiteralCounterexample

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace ExcursionRenewalExample
open ExcursionHavret ExcursionRenewalLinear

/-- Capped logarithmic integral of the heavy part, in closed form. -/
theorem heavy_cap (k : ℝ) {b : ℝ} (hb : 1 ≤ b) :
    IntegrableOn (fun x => tail k x * (x^k * min (Real.log x) b)) (Ioi (Real.exp 1)) ∧
    (∫ x in Ioi (Real.exp 1), tail k x * (x^k * min (Real.log x) b)) = Real.log b + 1 := by
  have hb0 : 0 < b := by linarith
  let g : ℝ → ℝ := fun u => u^(-2:ℝ) * min u b
  have hpt (u : ℝ) : Real.exp u • (tail k (Real.exp u) * ((Real.exp u)^k * min (Real.log (Real.exp u)) b)) = g u := by
    rw [smul_eq_mul, Real.log_exp, show Real.exp u * (tail k (Real.exp u) * ((Real.exp u)^k * min u b)) =
      (Real.exp u * (tail k (Real.exp u) * (Real.exp u)^k)) * min u b by ring, exp_tilt_moment]
  have h1 : IntegrableOn (fun u : ℝ => u⁻¹) (Ioc 1 b) := by
    have hc : ContinuousOn (fun u : ℝ => u⁻¹) (Icc 1 b) :=
      continuousOn_inv₀.mono fun u hu => (show u ≠ 0 by linarith [hu.1])
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun u : ℝ => b * u^(-2:ℝ)) (Ioi b) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hb0).const_mul b
  have e1 : ∀ u ∈ Ioc (1:ℝ) b, g u = u⁻¹ := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    simp only [g]
    rw [min_eq_left hu.2]
    nth_rw 2 [← Real.rpow_one u]
    rw [← Real.rpow_add hu0, show (-2:ℝ)+1 = -1 by norm_num, Real.rpow_neg_one]
  have e2 : ∀ u ∈ Ioi b, g u = b * u^(-2:ℝ) := by
    intro u hu
    simp only [g]
    rw [min_eq_right (mem_Ioi.mp hu).le, mul_comm]
  have g1 : IntegrableOn g (Ioc 1 b) := h1.congr_fun (fun u hu => (e1 u hu).symm) measurableSet_Ioc
  have g2 : IntegrableOn g (Ioi b) := h2.congr_fun (fun u hu => (e2 u hu).symm) measurableSet_Ioi
  have hun : Ioc 1 b ∪ Ioi b = Ioi (1:ℝ) := Ioc_union_Ioi_eq_Ioi hb
  have gI : IntegrableOn g (Ioi 1) := hun ▸ g1.union g2
  constructor
  · apply (integrableOn_comp_exp_Ioi _ _).mp
    simpa only [hpt] using gI
  · rw [← integral_comp_exp_Ioi]
    simp only [hpt]
    rw [← hun, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi g1 g2,
      setIntegral_congr_fun measurableSet_Ioc e1, setIntegral_congr_fun measurableSet_Ioi e2,
      ← intervalIntegral.integral_of_le hb, integral_inv_of_pos one_pos hb0, div_one,
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hb0]
    have : b^((-2:ℝ)+1) = b⁻¹ := by rw [show (-2:ℝ)+1 = -1 by norm_num, Real.rpow_neg_one]
    rw [this]
    field_simp
    norm_num
    ring

theorem law_cap {k : ℝ} (hk : 0 < k) {b : ℝ} (hb : 1 ≤ b) :
    (∫ x, x^k * min (Real.log x) b ∂law k) =
      weight k / D k * (Real.log b + 1) + (1 - weight k) * ((1/2:ℝ)^k * Real.log (1/2)) := by
  have hd := tail_mass_pos hk
  obtain ⟨hw0,hw1⟩ := weight_mem hk
  have hl : Real.log (1/2) ≤ b := (Real.log_nonpos (by norm_num) (by norm_num)).trans (by linarith)
  obtain ⟨hi,hv⟩ := heavy_cap k hb
  have hm := (integrable_unnormalized_iff k (f := fun x => x^k * min (Real.log x) b)).2 hi
  have hdi : Integrable (fun x : ℝ => x^k * min (Real.log x) b) (Measure.dirac (1/2:ℝ)) :=
    integrable_dirac eNorm_lt_top
  unfold law
  rw [integral_add_measure (hm.smul_measure ENNReal.ofReal_ne_top)
      (hdi.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, smul_eq_mul, smul_eq_mul, integral_unnormalized, hv, integral_dirac,
    ENNReal.toReal_ofReal (div_nonneg hw0.le hd.le), ENNReal.toReal_ofReal (sub_nonneg.mpr hw1.le),
    min_eq_left hl]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- An iid sequence with this law satisfies every hypothesis. -/
theorem root_of_law {k : ℝ} (hk : 0 < k) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = law k) : Root μ A k := by
  have hf : Measurable (fun x : ℝ => x^k) := (Real.continuous_rpow_const hk.le).measurable
  refine ⟨hA, ha, hi, fun i => (hd i).trans (hd 0).symm, ?_, hk, ?_, ?_⟩
  · intro h
    apply law_not_one hk
    rw [← hd 0, ae_map_iff (hA 0).aemeasurable (measurableSet_singleton _)]
    exact h
  · have := law_root_integrable (k := k)
    rw [← hd 0] at this
    exact (integrable_map_measure hf.aestronglyMeasurable (hA 0).aemeasurable).1 this
  · have := law_root hk
    rw [← hd 0, integral_map (hA 0).aemeasurable hf.aestronglyMeasurable] at this
    exact this

omit [IsProbabilityMeasure μ] in
theorem capped_mean_growth {k : ℝ} (hk : 0 < k) (hA : ∀ i, Measurable (A i))
    (hd : ∀ i, Measure.map (A i) μ = law k) :
    Tendsto (fun b => meanCap μ A k b / Real.log b) atTop (𝓝 (weight k / D k)) := by
  let c := weight k / D k
  let e := c + (1 - weight k) * ((1/2:ℝ)^k * Real.log (1/2))
  have hz : Tendsto (fun b : ℝ => c + e / Real.log b) atTop (𝓝 (c+0)) :=
    (Real.tendsto_log_atTop.const_div_atTop e).const_add c
  rw [add_zero] at hz
  refine hz.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with b hb
  have hl : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  have hf : Measurable (fun x : ℝ => x^k * min (Real.log x) b) :=
    (Real.continuous_rpow_const hk.le).measurable.mul (Real.measurable_log.min measurable_const)
  have hc : meanCap μ A k b = c * (Real.log b + 1) + (1 - weight k) * ((1/2:ℝ)^k * Real.log (1/2)) := by
    rw [← law_cap hk hb.le, ← hd 0, integral_map (hA 0).aemeasurable hf.aestronglyMeasurable]
    rfl
  rw [hc]
  simp only [e]
  field_simp
  ring

/-- The exact singular scale for this law at every integer root: smaller than the scale
`t^k log (1/t)` by the factor `log log (1/t)`. -/
theorem example_loglog (n : ℕ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = law ((n+1:ℕ):ℝ)) :
    let k : ℝ := ((n+1:ℕ):ℝ)
    Tendsto (fun t => (ExcursionPhysicalLambda.stationaryRate μ A t -
        ∑ j ∈ Finset.range n, ExcursionTaylorBridge.jet (ExcursionPhysicalCorrector.B μ (A 0) n) (j+1)*t^(j+1)) /
          (t^k * (Real.log t⁻¹ / Real.log (Real.log t⁻¹)))) (𝓝[>] 0)
      (𝓝 ((-1:ℝ)^n * ((delta μ A k)^2 / k) * (weight k / D k)⁻¹)) := by
  intro k
  have hk : 0 < k := by dsimp [k]; positivity
  exact ExcursionRenewalLaw.integer_root_loglog (root_of_law hk hA ha hi hd)
    (div_pos (weight_mem hk).1 (tail_mass_pos hk)) (capped_mean_growth hk hA hd)

end ExcursionRenewalExample
