module

public import RareGaussianRisk
public import RareFiniteMinimaxValue

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace RareGaussianRisk
open RareRandomizedRiskTransfer RareLimitingGaussian

theorem shifted_risk_likelihood (v : ℝ≥0) (h : ℝ) (f : ℝ → ℝ) (hf : Test f)
    (iW : Integrable (weight v h) (gaussianReal 0 v)) :
    risk (gaussianReal 0 v) (gaussianReal ((v:ℝ)*h) v) f =
      ∫ z, f z+weight v h z*(1-f z) ∂gaussianReal 0 v := by
  let Q := gaussianReal 0 v
  let W := weight v h
  have mW : Measurable W := ((measurable_const.mul measurable_id).sub measurable_const).exp
  have hW (z) : 0 ≤ W z := (Real.exp_pos _).le
  have hi : Integrable (fun z => W z*(1-f z)) Q := iW.mul_bdd
    (compl_test hf).1.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg ((compl_test hf).2 z).1]
      exact ((compl_test hf).2 z).2)
  rw [risk,integral_add (test_integrable hf) hi,
    ← RareGaussianExperiment.alternative_eq_shift v h,alternative,
    integral_withDensity_eq_integral_toReal_smul mW.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by simp only [ENNReal.toReal_ofReal (hW z),smul_eq_mul])

theorem shift_miss_le (v : ℝ≥0) (h t b : ℝ) (hle : h ≤ t) :
    (gaussianReal ((v:ℝ)*t) v).real (Iio b) ≤
      (gaussianReal ((v:ℝ)*h) v).real (Iio b) := by
  let Q := gaussianReal ((v:ℝ)*h) v
  let d := (v:ℝ)*(t-h)
  have hd : 0≤d := mul_nonneg v.coe_nonneg (sub_nonneg.mpr hle)
  have he : Q.map (fun z : ℝ => z+d) = gaussianReal ((v:ℝ)*t) v := by
    rw [gaussianReal_map_add_const]
    congr 1
    dsimp [d]
    ring
  rw [← he]
  have mm : Measurable (fun z : ℝ => z+d) := measurable_id.add_const d
  simp only [Measure.real,Measure.map_apply mm measurableSet_Iio]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun z hz => by
    change z+d<b at hz
    change z<b
    linarith))

-- Bounded budget for likelihood reduction and the threshold on the bracket.
set_option maxHeartbeats 550000 in
theorem gaussian_bracket_minimax (v : ℝ≥0) (hv : v ≠ 0) {h H : ℝ}
    (hh : 0<h) (hH : h≤H) :
    value (gaussianReal 0 v)
      (fun t : Icc h H => gaussianReal ((v:ℝ)*(t:ℝ)) v) =
        2 * normalTail (h * Real.sqrt (v:ℝ) / 2) := by
  let Q := gaussianReal 0 v
  let P (t : Icc h H) := gaussianReal ((v:ℝ)*(t:ℝ)) v
  let W := weight v h
  let b := (v:ℝ)*h/2
  let f (z : ℝ) : ℝ := if b ≤ z then 1 else 0
  let t₀ : Icc h H := ⟨h,le_rfl,hH⟩
  have mW : Measurable W := ((measurable_const.mul measurable_id).sub measurable_const).exp
  have iW : Integrable W Q := by
    have e (z : ℝ) : W z = Real.exp (-((v:ℝ)*h^2/2)) * Real.exp (h*z) := by
      rw [← Real.exp_add]
      unfold W weight
      congr 1
      ring
    rw [funext e]
    exact (integrable_exp_mul_gaussianReal _).const_mul _
  have fT : Test f := ⟨Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const, fun z => by by_cases hz : b ≤ z <;> simp [f,hz]⟩
  have fE (z : ℝ) : f z = if 1 ≤ W z then 1 else 0 := by
    have He : 1 ≤ W z ↔ b ≤ z := by
      unfold W weight
      rw [Real.one_le_exp_iff]
      have he : h*z - (v:ℝ)*h^2/2 = h*(z-b) := by dsimp [b]; ring
      rw [he,mul_nonneg_iff_of_pos_left hh,sub_nonneg]
    simp only [f,He]
  have fC : (fun z => 1-f z) = (Iio b).indicator (fun _ => (1:ℝ)) := by
    funext z
    by_cases hz : b ≤ z
    · simp [f,hz,not_lt_of_ge hz]
    · simp [f,hz,lt_of_not_ge hz]
  have fR (t : Icc h H) :
      risk Q (P t) f = (∫ z, f z ∂Q) + (P t).real (Iio b) := by
    rw [risk,fC,integral_indicator measurableSet_Iio,integral_const,smul_eq_mul,mul_one]
    rw [Measure.real,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hR : risk Q (P t₀) f = ∫ z, min 1 (W z) ∂Q := by
    change risk (gaussianReal 0 v) (gaussianReal ((v:ℝ)*h) v) f = _
    rw [shifted_risk_likelihood _ _ _ fT iW]
    simp_rw [fE]
    exact (RareFiniteMinimax.likelihood_threshold_attains _ W).symm
  rw [← risk_eq_two_standard_tails v hv h hh]
  refine RareFiniteMinimaxValue.value_eq_of_attainment Q P t₀ _ ?_ f fT ?_
  · intro f' hf'
    change _ ≤ risk (gaussianReal 0 v) (gaussianReal ((v:ℝ)*h) v) f'
    rw [shifted_risk_likelihood _ _ _ hf' iW]
    exact RareFiniteMinimax.likelihood_threshold Q W f' iW mW
      (fun _ => (Real.exp_pos _).le) hf'.1 hf'.2
  · intro t
    rw [← hR,fR,fR]
    exact add_le_add_right (shift_miss_le v h t b t.property.1) _

end RareGaussianRisk
