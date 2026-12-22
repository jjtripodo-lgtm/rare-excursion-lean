module

public import ExcursionFiniteLyapunov
public import ExcursionHeadlineNonzero
public import ExcursionActualRational
public import ExcursionInfiniteLyapunov
public import ExcursionPhysicalInteger

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.Operator ENNReal Classical
namespace ExcursionAllRoots
open ExcursionHeadlineConstants ExcursionPerpetuityAtRoot ExcursionTaylorBridge
open ExcursionPhysicalCorrector

noncomputable def degree (κ : ℝ) : ℕ := ⌈κ⌉₊ - 1

def integerRoot (κ : ℝ) : Prop := ((degree κ + 1 : ℕ) : ℝ) = κ

noncomputable def scale (κ t : ℝ) : ℝ :=
  if integerRoot κ then t^κ * Real.log t⁻¹ else t^κ

noncomputable def prefactor (κ : ℝ) : ℝ :=
  if integerRoot κ then (-1:ℝ)^degree κ else Real.pi / Real.sin (Real.pi*κ)

noncomputable def polynomial {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (κ t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (degree κ), jet (B μ (A 0) (degree κ)) (j+1)*t^(j+1)

noncomputable def logTilt {Ω : Type*} (A : ℕ → Ω → ℝ) (κ : ℝ) (x : Ω) : ℝ :=
  (A 0 x)^κ * Real.log (A 0 x)

noncomputable def increment {Ω : Type*} (A : ℕ → Ω → ℝ) (κ : ℝ) (x : Ω) : ℝ :=
  ExcursionIncrement.inc κ (perpetuity A x-1)

noncomputable def coefficient {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (κ : ℝ) : ℝ :=
  if Integrable (logTilt A κ) μ then prefactor κ*(∫ x, increment A κ x ∂μ)^2 /
    (κ * ∫ x, logTilt A κ x ∂μ) else 0

theorem degree_lt {κ : ℝ} (hk : 0 < κ) : (degree κ : ℝ) < κ := by
  rcases root_classification hk with h | h
  · change ((degree κ+1:ℕ):ℝ) = κ at h
    rw [Nat.cast_succ] at h
    linarith
  · exact h.1

theorem prefactor_ne_zero {κ : ℝ} (hk : 0 < κ) : prefactor κ ≠ 0 := by
  by_cases h : integerRoot κ
  · rw [prefactor,ite_eq_left h]
    exact pow_ne_zero _ (by norm_num)
  · rw [prefactor,ite_eq_right h]
    rcases root_classification hk with h' | h'
    · exact (h h').elim
    · exact div_ne_zero Real.pi_ne_zero (sin_noninteger h'.1 h'.2)

theorem classified_noninteger {κ : ℝ} (hk : 0 < κ) (h : ¬ integerRoot κ) :
    (degree κ : ℝ) < κ ∧ κ < (degree κ : ℝ)+1 := by
  rcases root_classification hk with h' | h'
  · exact False.elim (h h')
  · exact h'

/-- Exact Theorem 1 of the manuscript in one endpoint, for every positive
nonarithmetic moment root, with actual operator-norm growth and the full
finite/infinite tilted-mean distinction. -/
theorem actual_all_positive_roots {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))) {κ : ℝ} (hk : 0 < κ)
    (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c)) :
    (∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ x ∂μ,
      Tendsto (fun m => ExcursionTerminalCorrection.growth (Real.sqrt t) (fun i => A i x) m)
        atTop (𝓝 (ExcursionPhysicalLambda.stationaryRate μ A t))) ∧
    Tendsto (fun t => (ExcursionPhysicalLambda.stationaryRate μ A t - polynomial μ A κ t)/scale κ t)
      (𝓝[>] 0) (𝓝 (coefficient μ A κ)) ∧
    (coefficient μ A κ ≠ 0 ↔ Integrable (logTilt A κ) μ) ∧
    (Integrable (increment A κ) μ ∧ 0 < ∫ x, increment A κ x ∂μ) ∧
    (Integrable (logTilt A κ) μ → 0 < ∫ x, logTilt A κ x ∂μ) ∧
    (¬ Integrable (logTilt A κ) μ →
      (∫⁻ w, ENNReal.ofReal w ∂ExcursionRenewalEquation.tiltedLog
        (ExcursionRenewalEquation.actualMultiplier μ A) κ) = ⊤) ∧
    (∀ r < degree κ,
      let l := ExcursionActualRational.regularExpr (degree κ) (r+1)
      ExcursionActualRational.RationalPrefix (r+1) l ∧ 0 < l (moments μ (A 0)) ∧
      jet (B μ (A 0) (degree κ)) (r+1) = (-1:ℝ)^(r+2)*l (moments μ (A 0))) := by
  have hm := actual_tilted_mean μ A (hA 0) (ha 0) hnot hk hki hroot
  refine ⟨fun t ht => ExcursionPhysicalLambda.actual_top_lyapunov μ A hA ha hi hd hnot hk hki hroot ht,
    ?_, normalized_nonzero_iff μ A hA ha hi hd hnot hk hki hroot _ (prefactor_ne_zero hk),
    delta_positive μ A hA ha hi hd hnot hk hki hroot, hm.1, hm.2.1,
    ExcursionActualRational.actual_regular_rational μ (A 0) (hA 0) (ha 0) hnot hk hki hroot
      (degree κ) (degree_lt hk)⟩
  by_cases h : integerRoot κ
  · have he : ((degree κ+1:ℕ):ℝ) = κ := h
    have hI : Integrable (fun x => (A 0 x)^((degree κ+1:ℕ):ℝ)) μ := by rwa [he]
    have h1 : (∫ x, (A 0 x)^((degree κ+1:ℕ):ℝ) ∂μ) = 1 := by rwa [he]
    have hInt := (ExcursionPhysicalInteger.actual_integer_lyapunov μ A hA ha hi hd hnot
        (degree κ) hI h1 hna).2
    simp only [he] at hInt
    by_cases hL : Integrable (logTilt A κ) μ
    · have hL' : Integrable (fun x => (A 0 x)^κ * Real.log (A 0 x)) μ := hL
      simpa only [scale,prefactor,coefficient,ite_eq_left h,polynomial,logTilt,increment,
        ite_eq_left hL,ite_eq_left hL'] using hInt
    · have hL' : ¬ Integrable (fun x => (A 0 x)^κ * Real.log (A 0 x)) μ := hL
      simpa only [scale,coefficient,ite_eq_left h,polynomial,ite_eq_right hL,ite_eq_right hL'] using hInt
  · obtain ⟨hl,hu⟩ := classified_noninteger hk h
    by_cases hL : Integrable (logTilt A κ) μ
    · have hFin := (ExcursionFiniteLyapunov.actual_noninteger_finite_tilt μ A hA ha hi hd hnot
        (degree κ) hl hu hki hroot hna hL).2
      have hc := show Real.pi * ((∫ x, increment A κ x ∂μ)^2 /
          (κ * ∫ x, logTilt A κ x ∂μ)) / Real.sin (Real.pi*κ) = coefficient μ A κ by
        rw [coefficient,ite_eq_left hL,prefactor,ite_eq_right h]
        ring
      simp only [scale,ite_eq_right h]
      rw [← hc]
      exact hFin
    · simpa only [scale,coefficient,ite_eq_right h,ite_eq_right hL,polynomial] using
        (ExcursionInfiniteLyapunov.actual_noninteger_infinite_tilt μ A hA ha hi hd hnot
          (degree κ) hl hu hki hroot hna hL).2

end ExcursionAllRoots
