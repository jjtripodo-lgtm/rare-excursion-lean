module

public import ExcursionGoldie

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical

namespace ExcursionRenewalEquation

theorem tilted_lattice_iff_original {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hA : Measurable (A 0)) (hn : ∀ x, 0 ≤ A 0 x)
    {κ : ℝ} (hk : 0 < κ) (c : ℝ) :
    (∀ᵐ w ∂tiltedLog (actualMultiplier ρ A) κ, w ∈ AddSubgroup.zmultiples c) ↔
    (∀ᵐ x ∂ρ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c) := by
  let ν := actualMultiplier ρ A
  have hlog : Measurable (fun a : ℝ≥0 => Real.log (a:ℝ)) :=
    Real.measurable_log.comp measurable_subtype_coe
  have hs : MeasurableSet ((AddSubgroup.zmultiples c : AddSubgroup ℝ) : Set ℝ) := by
    change MeasurableSet (Set.range fun z : ℤ => z • c)
    exact Set.countable_range _ |>.measurableSet
  have hpre : MeasurableSet {a : ℝ≥0 | density κ a ≠ 0 →
      Real.log (a:ℝ) ∈ AddSubgroup.zmultiples c} :=
    by
      convert (measurableSet_singleton (0:ℝ≥0∞)).preimage (density_meas κ) |>.union (hs.preimage hlog) using 1
      ext a
      change (_ → _) ↔ (_ = 0 ∨ _)
      tauto
  have hto : Measurable (fun x => Real.toNNReal (A 0 x)) := measurable_real_toNNReal.comp hA
  unfold tiltedLog
  rw [ae_map_iff (p := fun w : ℝ => w ∈ AddSubgroup.zmultiples c) hlog.aemeasurable hs,
    ae_withDensity_iff (density_meas κ)]
  change (∀ᵐ a ∂Measure.map (fun x => (A 0 x).toNNReal) ρ, _) ↔ _
  rw [ae_map_iff (p := fun a : ℝ≥0 => density κ a ≠ 0 →
    Real.log (a:ℝ) ∈ AddSubgroup.zmultiples c) hto.aemeasurable hpre]
  have hpoint (x : Ω) :
      (density κ (A 0 x).toNNReal ≠ 0 → Real.log ((A 0 x).toNNReal:ℝ) ∈
        AddSubgroup.zmultiples c) ↔ 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c := by
    rw [density, Real.coe_toNNReal _ (hn x)]
    by_cases hx : 0 < A 0 x
    · simp only [hx, Real.rpow_pos_of_pos hx, ENNReal.ofReal_ne_zero_iff, true_implies]
    · have h0 : A 0 x = 0 := le_antisymm (le_of_not_gt hx) (hn x)
      simp [h0, Real.zero_rpow hk.ne']
  simp only [hpoint]

theorem tilted_log_mean_original {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hA : Measurable (A 0)) (hn : ∀ x, 0 ≤ A 0 x) (κ : ℝ) :
    let F := tiltedLog (actualMultiplier ρ A) κ
    ((∫ w, w ∂F) = (∫ x, (A 0 x)^κ * Real.log (A 0 x) ∂ρ)) ∧
    (Integrable (fun w : ℝ => w) F ↔
      Integrable (fun x => (A 0 x)^κ * Real.log (A 0 x)) ρ) := by
  let ν := actualMultiplier ρ A
  have hlog : Measurable (fun a : ℝ≥0 => Real.log (a:ℝ)) :=
    Real.measurable_log.comp measurable_subtype_coe
  have hto : Measurable (fun x => Real.toNNReal (A 0 x)) := measurable_real_toNNReal.comp hA
  have hd : ∀ᵐ a ∂ν, density κ a < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hP : Measurable (fun a : ℝ≥0 => (a:ℝ)^κ * Real.log (a:ℝ)) :=
    (measurable_subtype_coe.pow_const _).mul hlog
  have hval (a : ℝ≥0) : (density κ a).toReal = (a:ℝ)^κ :=
    ENNReal.toReal_ofReal (Real.rpow_nonneg a.coe_nonneg _)
  have hcomp (x : Ω) :
      ((A 0 x).toNNReal:ℝ)^κ * Real.log ((A 0 x).toNNReal:ℝ) =
        (A 0 x)^κ * Real.log (A 0 x) := by rw [Real.coe_toNNReal _ (hn x)]
  dsimp only [tiltedLog]
  constructor
  · rw [integral_map hlog.aemeasurable (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul (density_meas κ) hd]
    simp only [hval, smul_eq_mul]
    change (∫ a, (a:ℝ)^κ * Real.log (a:ℝ) ∂Measure.map
        (fun x => Real.toNNReal (A 0 x)) ρ) = _
    rw [integral_map hto.aemeasurable hP.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hcomp)
  · rw [integrable_map_measure (by fun_prop) hlog.aemeasurable,
      integrable_withDensity_iff (density_meas κ) hd]
    simp only [Function.comp_def, hval, mul_comm (Real.log _)]
    change Integrable _ (Measure.map (fun x => Real.toNNReal (A 0 x)) ρ) ↔ _
    rw [integrable_map_measure hP.aestronglyMeasurable hto.aemeasurable]
    exact integrable_congr (ae_of_all _ hcomp)

end ExcursionRenewalEquation

namespace ExcursionRenewalEquation
open ExcursionPerpetuityAtRoot

/-- Lemma 2 in the manuscript's original-law coordinates. The log mean is
tested for integrability in the original multiplier law, with log 0 = 0
and κ > 0. In the infinite-mean branch the limit is exactly zero. -/
theorem iid_power_tail_and_uniform_bound {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A ρ) (hd : ∀ n, Measure.map (A n) ρ = Measure.map (A 0) ρ)
    (hnot : ¬ (A 0 =ᵐ[ρ] fun _ => (1 : ℝ)))
    {κ : ℝ} (hk : 0 < κ) (hkI : Integrable (fun x => (A 0 x)^κ) ρ)
    (hroot : (∫ x, (A 0 x)^κ ∂ρ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂ρ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c)) :
    let X := fun x => perpetuity A x - 1
    let Δ := ∫ x, ExcursionIncrement.inc κ (X x) ∂ρ
    let logTilt := fun x => (A 0 x)^κ * Real.log (A 0 x)
    (Tendsto (fun y => y^κ * (ρ {x | y < X x}).toReal) atTop
      (𝓝 (if Integrable logTilt ρ then Δ / (κ * ∫ x, logTilt x ∂ρ) else 0))) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ y > 0, (ρ {x | y < X x}).toReal ≤ K/y^κ := by
  classical
  dsimp only
  have h := actual_iid_goldie_tail A hA hn hi hd hnot hk hkI hroot
    (fun c hc q => hna c hc ((tilted_lattice_iff_original ρ A (hA 0) (hn 0) hk c).1 q))
  refine ⟨?_, power_tail_uniform ρ _ hk.le h⟩
  obtain ⟨hm,hI⟩ := tilted_log_mean_original ρ A (hA 0) (hn 0) κ
  unfold ExcursionBlackwell.density at h
  rw [hI, hm] at h
  convert h using 2
  split <;> simp [*, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

end ExcursionRenewalEquation
