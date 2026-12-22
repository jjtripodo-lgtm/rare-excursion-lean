module

public import RareGaussianExperiment

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace RareGaussianRisk

noncomputable def normalTail (t : ℝ) : ℝ := (gaussianReal 0 1).real (Ici t)

theorem reflected_tail (v : ℝ≥0) (b : ℝ) (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Ici b) = (gaussianReal (2*b) v).real (Iio b) := by
  have hm : Measurable (fun x : ℝ => 2*b-x) := measurable_const.sub measurable_id
  rw [← show (gaussianReal 0 v).map (fun x => 2*b-x) = gaussianReal (2*b) v by rw [gaussianReal_map_const_sub,sub_zero]]
  simp only [Measure.real,Measure.map_apply hm measurableSet_Iio]
  have hs : (fun x : ℝ => 2*b-x) ⁻¹' Iio b = Ioi b := by
    ext x
    simp only [mem_preimage,mem_Iio,mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [hs]
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have hSet : Ioi b ∪ {b} = Ici b := by
    ext z
    simp only [mem_union,mem_Ioi,mem_singleton_iff,mem_Ici]
    constructor
    · rintro (h|rfl)
      · exact h.le
      · exact le_rfl
    · intro h
      rcases lt_or_eq_of_le h with h|h
      · exact Or.inl h
      · exact Or.inr h.symm
  rw [← hSet, measure_union (by simp) (measurableSet_singleton b),measure_singleton,add_zero]

-- Bounded elaboration for Gaussian density and affine normalization.
set_option maxHeartbeats 375000 in
theorem risk_eq_two_standard_tails (v : ℝ≥0) (hv : v ≠ 0) (h : ℝ) (hh : 0<h) :
    (∫ z, min 1 (RareLimitingGaussian.weight v h z) ∂gaussianReal 0 v) =
      2 * normalTail (h * Real.sqrt (v:ℝ) / 2) := by
  let Q := gaussianReal 0 v
  let W := RareLimitingGaussian.weight v h
  let b := (v:ℝ)*h/2
  have mw : Measurable W := ((measurable_const.mul measurable_id).sub measurable_const).exp
  have wpos (z : ℝ) : 0 ≤ W z := (Real.exp_pos _).le
  have threshold (z : ℝ) : 1 ≤ W z ↔ b ≤ z := by
    unfold W RareLimitingGaussian.weight b
    rw [Real.one_le_exp_iff]
    have he : h*z - (v:ℝ)*h^2/2 = h*(z-(v:ℝ)*h/2) := by ring
    rw [he, mul_nonneg_iff_of_pos_left hh,sub_nonneg]
  have hW : (∫ z in Iio b, W z ∂Q) = (gaussianReal ((v:ℝ)*h) v).real (Iio b) := by
    have hp := RareGaussianExperiment.alternative_eq_shift v h
    rw [← hp, RareLimitingGaussian.alternative, Measure.real,
      withDensity_apply _ measurableSet_Iio,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ wpos) mw.aestronglyMeasurable]
  have hbounded : Integrable (fun z => min 1 (W z)) Q := by
    apply Integrable.of_bound (measurable_const.min mw).aestronglyMeasurable 1
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (wpos z))]
      exact min_le_left _ _
  have hs (z : ℝ) (hz : z ∈ Ici b) : min 1 (W z) = 1 :=
    min_eq_left ((threshold z).2 hz)
  have ht (z : ℝ) (hz : z ∈ Iio b) : min 1 (W z) = W z :=
    min_eq_right (le_of_not_ge (fun q => (not_le_of_gt hz) ((threshold z).1 q)))
  change (∫ z, min 1 (W z) ∂Q) = _
  rw [← integral_add_compl measurableSet_Ici hbounded, compl_Ici,
    setIntegral_congr_fun measurableSet_Ici hs, setIntegral_congr_fun measurableSet_Iio ht,
    hW, integral_const, smul_eq_mul,mul_one]
  rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  change Q.real (Ici b) + (gaussianReal ((v:ℝ)*h) v).real (Iio b) = _
  have hbb : (v:ℝ)*h=2*b := by dsimp [b]; ring
  rw [hbb, ← reflected_tail v b hv, ← two_mul]
  apply congrArg (fun a : ℝ => 2*a)
  let s := Real.sqrt (v:ℝ)
  have hvp : (0:ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hsp : 0 < s := Real.sqrt_pos.2 hvp
  have hsq : s^2 = (v:ℝ) := Real.sq_sqrt hvp.le
  have hnormal : Q.map (fun z : ℝ => z/s) = gaussianReal 0 1 := by
    rw [gaussianReal_map_div_const, zero_div]
    congr 1
    apply NNReal.eq
    change (v:ℝ)/s^2 = 1
    rw [hsq,div_self hvp.ne']
  unfold normalTail
  rw [← hnormal]
  have hm : Measurable (fun z : ℝ => z/s) := measurable_id.div_const s
  simp only [Measure.real,Measure.map_apply hm measurableSet_Ici]
  congr 2
  ext z
  simp only [mem_Ici,mem_preimage]
  rw [le_div_iff₀ hsp]
  have he : (h*Real.sqrt (v:ℝ)/2) * s = b := by
    change (h*s/2)*s = b
    calc
      _ = s^2*h/2 := by ring
      _ = b := by rw [hsq]
  rw [he]

end RareGaussianRisk
