module

public import ExcursionRenewalEquation
public import ExcursionHarmonicAverages

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal
namespace ExcursionSmooth

noncomputable def smooth (U : Measure ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, φ (x-z) ∂U

theorem integrable_of_supported_bound (U : Measure ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) (hf : U s ≠ ⊤)
    {f : ℝ → ℝ} (hm : Measurable f) {B : ℝ}
    (hB : ∀ z, |f z| ≤ B) (hsupp : ∀ z ∉ s, f z = 0) :
    Integrable f U ∧ |∫ z, f z ∂U| ≤ U.real s * B := by
  have hI : Integrable (s.indicator (fun _ => B)) U :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hf)
  have hdom (z : ℝ) : ‖f z‖ ≤ s.indicator (fun _ => B) z := by
    by_cases hz : z ∈ s
    · simpa [Real.norm_eq_abs, hz] using hB z
    · simp [hz, hsupp z hz]
  refine ⟨hI.mono' hm.aestronglyMeasurable (.of_forall hdom), ?_⟩
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, ‖f z‖ ∂U := norm_integral_le_integral_norm _
    _ ≤ ∫ z, s.indicator (fun _ => B) z ∂U :=
      integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hI (.of_forall hdom)
    _ = _ := by rw [integral_indicator hs, integral_const, measureReal_restrict_apply_univ, smul_eq_mul]

private theorem translates_supported {φ : ℝ → ℝ} {R : ℝ}
    (hs : ∀ z ∉ Icc (-R) R, φ z = 0) (x z : ℝ) (hz : z ∉ Icc (x-R) (x+R)) :
    φ (x-z) = 0 := by
  apply hs
  intro hh
  apply hz
  exact ⟨by linarith [hh.2], by linarith [hh.1]⟩

theorem smooth_control (U : Measure ℝ) (φ : ℝ → ℝ) {R B : ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (hs : ∀ z ∉ Icc (-R) R, φ z = 0)
    (hb : ∀ z, |φ z| ≤ B) (C : ℝ≥0)
    (hf : ∀ x, U (Icc (x-R) (x+R)) ≠ ⊤)
    (hc : ∀ x, U.real (Icc (x-R) (x+R)) ≤ C) :
    (∀ x, Integrable (fun z => φ (x-z)) U) ∧
    (∀ x, |smooth U φ x| ≤ C * B) ∧ LipschitzWith ((2 : ℝ≥0) * C * K) (smooth U φ) := by
  have hb0 : 0 ≤ B := (abs_nonneg (φ 0)).trans (hb 0)
  have h (x : ℝ) := integrable_of_supported_bound U measurableSet_Icc (hf x)
    (hφ.continuous.measurable.comp (measurable_const.sub measurable_id))
    (fun z => hb (x-z)) (translates_supported hs x)
  refine ⟨fun x => (h x).1, fun x => (h x).2.trans (mul_le_mul_of_nonneg_right (hc x) hb0), ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  let A := Icc (x-R) (x+R)
  let D := Icc (y-R) (y+R)
  have hf' : U (A ∪ D) ≠ ⊤ :=
    ((measure_union_le A D).trans_lt ((ENNReal.add_lt_top).2
      ⟨lt_top_iff_ne_top.2 (hf x), lt_top_iff_ne_top.2 (hf y)⟩)).ne
  have hdom (z : ℝ) : |φ (x-z) - φ (y-z)| ≤ (K:ℝ) * |x-y| := by
    have hh := (lipschitzWith_iff_dist_le_mul.mp hφ) (x-z) (y-z)
    rwa [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right] at hh
  have hd := (integrable_of_supported_bound U (measurableSet_Icc.union measurableSet_Icc)
    hf' ((hφ.continuous.measurable.comp (measurable_const.sub measurable_id)).sub
      (hφ.continuous.measurable.comp (measurable_const.sub measurable_id)))
    hdom (fun z hz => by
      change φ (x-z) - φ (y-z) = 0
      rw [translates_supported hs x z (fun h => hz (Or.inl h)),
        translates_supported hs y z (fun h => hz (Or.inr h)), sub_zero])).2
  have hmass : U.real (A ∪ D) ≤ 2 * (C:ℝ) := by
    have hh := (measureReal_union_le (μ := U) A D).trans (add_le_add (hc x) (hc y))
    linarith
  rw [Real.dist_eq, Real.dist_eq, smooth, smooth, ← integral_sub (f := fun z => φ (x-z)) (g := fun z => φ (y-z)) (h x).1 (h y).1]
  calc
    _ ≤ U.real (A ∪ D) * ((K:ℝ) * |x-y|) := hd
    _ ≤ (2 * (C:ℝ)) * ((K:ℝ) * |x-y|) :=
      mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = _ := by push_cast; ring

theorem smooth_renewal (U F : Measure ℝ) [SFinite U] [IsProbabilityMeasure F]
    (he : U = Measure.dirac 0 + U.conv F)
    (φ : ℝ → ℝ) (hm : Measurable φ) (hn : ∀ x, 0 ≤ φ x)
    (hi : ∀ x, Integrable (fun z => φ (x-z)) U)
    (hc : Continuous (smooth U φ)) :
    ∀ x, smooth U φ x = φ x + ∫ y, smooth U φ (x-y) ∂F := by
  intro x
  have hle : U.conv F ≤ U := by
    conv_rhs => rw [he]
    exact Measure.le_add_left le_rfl
  have hdir : Integrable (fun z => φ (x-z)) (Measure.dirac 0) := integrable_dirac (by finiteness)
  have hconv := (hi x).mono_measure hle
  have eq0 : smooth U φ x = φ x + ∫ z, φ (x-z) ∂(U.conv F) := by
    unfold smooth
    conv_lhs => rw [he, integral_add_measure hdir hconv]
    simp
  rw [eq0]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun z => φ (x-z)) (.of_forall fun _ => hn _) (hm.comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable]
  rw [Measure.lintegral_conv (f := fun z => ENNReal.ofReal (φ (x-z))) (hf := (hm.comp (measurable_const.sub measurable_id)).ennreal_ofReal)]
  rw [lintegral_lintegral_swap (f := fun z y : ℝ => ENNReal.ofReal (φ (x-(z+y)))) (by
    exact ((hm.comp (measurable_const.sub (measurable_fst.add measurable_snd))).ennreal_ofReal).aemeasurable)]
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun y => smooth U φ (x-y)) (.of_forall fun _ => integral_nonneg fun _ => hn _)
    (hc.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro y
  rw [smooth, ofReal_integral_eq_lintegral_ofReal (hi _) (.of_forall fun _ => hn _)]
  apply lintegral_congr
  intro z
  congr 2; ring

end ExcursionSmooth
