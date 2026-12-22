module

public import RareCanonicalCompactScaled
public import RareRetainedRootArray
public import RareRawUniformParameters

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal BigOperators ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareBlockBudgets RareVisibleCompactBridge RareCompactExperiment RareSequenceComparison
open RareFiniteCharacteristicGrid RareGaussianProductGrid RareBlockCharacteristic ExcursionPerpetuityAtRoot RareStationaryStripBounds

noncomputable section
-- Bounded budget for applying the physical and stationary experiment joins.
set_option maxHeartbeats 950000 in
theorem raw_heavy_of_limit_experiment {Y Ξ : Type*} [MeasurableSpace Y] [MeasurableSpace Ξ]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) (n : ℝ → ℕ) {q H κ τ : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0<H) (hk1 : 1<κ) (hk2 : κ<2)
    (hne : ¬ (fun w => multiplier q r 0 w) =ᵐ[Measure.infinitePi (fun _ : ℕ => μ)] fun _ => (1:ℝ))
    (hkI : Integrable (fun w => (multiplier q r 0 w)^κ) (Measure.infinitePi (fun _ : ℕ => μ)))
    (hroot : (∫ w, (multiplier q r 0 w)^κ ∂Measure.infinitePi (fun _ : ℕ => μ))=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ),
      0 < multiplier q r 0 w → Real.log (multiplier q r 0 w) ∈ AddSubgroup.zmultiples b))
    (hm : Integrable (fun w => (multiplier q r 0 w)^κ*Real.log (multiplier q r 0 w))
      (Measure.infinitePi (fun _ : ℕ => μ)))
    (hT : Tendsto (fun a => (n a:ℝ)*a^κ) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (Q : Measure Ξ) [IsProbabilityMeasure Q] (g : ℝ → Ξ → ℝ)
    (mg : ∀ h ∈ Icc 0 H, Measurable (g h))
    (ig : ∀ h ∈ Icc 0 H, Integrable (fun w => Real.exp (g h w)) Q)
    (g1 : ∀ h ∈ Icc 0 H, (∫ w, Real.exp (g h w) ∂Q)=1)
    (hcf : let P := Measure.infinitePi (fun _ : ℕ => μ)
      let A := multiplier q r
      let Δ := ∫ w, ExcursionIncrement.inc κ (perpetuity A w-1) ∂P
      let M := ∫ w, (A 0 w)^κ*Real.log (A 0 w) ∂P
      ∀ (k : ℕ) (h : Fin k → ℝ), (∀ j, h j ∈ Icc 0 H) → ∀ t : Grid k,
        charFun (Q.map (logGrid (fun j => g (h j)))) t =
          Complex.exp (τ • (((((1-q)/q)^κ*Δ^2)/M) •
            (∫ x in Ioi (0:ℝ), x^(-1-κ) • test t.ofLp h x)))) :
    ∀ δ > 0, ∀ᶠ a in 𝓝[>] (0:ℝ),
      compare (originalObservationLaw μ ν q a (n a))
        (fun h => RareGridComparison.reweight Q (fun w => Real.exp (g h w))) (Icc 0 H) δ := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A := multiplier q r
  have mA (j : ℕ) : Measurable (A j) := (mr.const_mul q).comp (measurable_pi_apply j)
  have nA (j : ℕ) (w : ℕ → Y) : 0 ≤ A j w := mul_nonneg hq.le (hr (w j))
  have eA (j : ℕ) : Measure.map (A j) P = Measure.map (fun w => q*r w) μ := by
    rw [show A j = (fun w => q*r w) ∘ (fun w : ℕ → Y => w j) by rfl,
      ← Measure.map_map (mr.const_mul q) (measurable_pi_apply j)]
    exact congrArg (Measure.map (fun w => q*r w))
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).map_eq
  have iA : iIndepFun A P := iIndepFun_infinitePi (X := fun _ => fun y => q*r y)
    (fun _ => mr.const_mul q)
  have IA (j : ℕ) : Integrable (A j) P :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).integrable_comp
      (mr.const_mul q).aestronglyMeasurable).2 (ir.const_mul q)
  have qA (j : ℕ) : (∫⁻ w, ENNReal.ofReal (A j w) ∂P) = ENNReal.ofReal q := by
    rw [← ofReal_integral_eq_lintegral_ofReal (IA j) (ae_of_all _ (nA j))]
    congr 1
    change (∫ w, q*r (w j) ∂P) = q
    let B (w : ℕ → Y) := w j
    have hmap : Measure.map B P = μ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).map_eq
    calc
      _ = ∫ y, q*r y ∂Measure.map B P := (integral_map
        (show AEMeasurable B P from (measurable_pi_apply j).aemeasurable)
        (mr.const_mul q).aestronglyMeasurable).symm
      _ = q := by rw [hmap,integral_const_mul,h1,mul_one]
  have hQ (h : ℝ) (hh : h ∈ Icc 0 H) :
      IsProbabilityMeasure (RareGridComparison.reweight Q (fun w => Real.exp (g h w))) := by
    constructor
    unfold RareGridComparison.reweight
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (ig h hh) (ae_of_all _ fun _ => Real.exp_nonneg _),
      g1 h hh,ENNReal.ofReal_one]
  apply raw_from_exact_interior_product μ ν r mr ir hr h1 y₀ n hq hq1 _ hQ
  · intro δ hδ
    apply original_root_compact_block_comparison μ ν r mr ir hr h1 hν y₀ n (τ := τ) hq hq1 hH.le hk1 hk2.le
      hne hkI hroot hna ?_ hδ
    simpa only [ite_eq_right hk2.ne] using hT
  · apply canonical_compact_scaled μ r mr hr ir h1 y₀ n hq hq1 hH Q g mg ig g1
    intro k h hh t
    rw [hcf k h hh t]
    exact RareStationaryCharacteristicProduct.interior_stationary_heavy_product P A mA nA
      (fun j => (eA j).trans (eA 0).symm) iA hne hk1 hk2 hq hq1 qA IA hkI hroot hna hm
      t.ofLp h hH.le hh n hT

end
end RarePhysicalFamilyApprox
