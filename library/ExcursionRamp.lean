module

public import ExcursionWindowCap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology
namespace ExcursionRamp

def cap (a b e x : ℝ) : ℝ := max 0 (min e (min (x-a) (b-x)))

theorem cap_lipschitz (a b e : ℝ) : LipschitzWith 1 (cap a b e) := by
  have ha : LipschitzWith 1 (fun x : ℝ => x-a) := by
    simpa using (LipschitzWith.id.sub (LipschitzWith.const a))
  have hb : LipschitzWith 1 (fun x : ℝ => b-x) := by
    simpa using ((LipschitzWith.const b).sub LipschitzWith.id)
  change LipschitzWith 1 (fun x => max 0 (min e (min (x-a) (b-x))))
  simpa only [max_self, max_eq_right (zero_le : (0 : ℝ≥0) ≤ 1)] using (LipschitzWith.const (0:ℝ)).max ((LipschitzWith.const e).min (ha.min hb))

theorem cap_nonneg (a b e x : ℝ) : 0 ≤ cap a b e x := le_max_left _ _

theorem cap_le {a b e x : ℝ} (he : 0 ≤ e) : cap a b e x ≤ e :=
  max_le he (min_le_left _ _)

theorem cap_zero {a b e x : ℝ} (hx : x ∉ Ioo a b) : cap a b e x = 0 := by
  apply le_antisymm _ (cap_nonneg _ _ _ _)
  apply max_le le_rfl
  apply (min_le_right _ _).trans
  by_cases h : x ≤ a
  · exact (min_le_left _ _).trans (sub_nonpos.mpr h)
  · have h' : b ≤ x := le_of_not_gt (fun h' => hx ⟨lt_of_not_ge h,h'⟩)
    exact (min_le_right _ _).trans (sub_nonpos.mpr h')

theorem cap_flat {a b e x : ℝ} (he : 0 ≤ e) (hx : x ∈ Icc (a+e) (b-e)) :
    cap a b e x = e := by
  have h₁ : e ≤ x-a := by linarith [hx.1]
  have h₂ : e ≤ b-x := by linarith [hx.2]
  unfold cap
  rw [min_eq_left (le_min h₁ h₂), max_eq_right he]

theorem cap_int_bracket (U : Measure ℝ) {a b e t : ℝ} (he : 0 ≤ e)
    (h₁ : U (Icc (t-b) (t-a)) ≠ ⊤) (h₂ : U (Icc (t-(b-e)) (t-(a+e))) ≠ ⊤)
    (h₃ : U (Ioc (t-b) (t-a)) ≠ ⊤) :
    U.real (Icc (t-(b-e)) (t-(a+e))) * e ≤ ∫ z, cap a b e (t-z) ∂U ∧
    (∫ z, cap a b e (t-z) ∂U) ≤ U.real (Ioc (t-b) (t-a)) * e := by
  have hc : Integrable (fun z => cap a b e (t-z)) U :=
    (ExcursionSmooth.integrable_of_supported_bound U measurableSet_Icc h₁
      ((cap_lipschitz a b e).continuous.measurable.comp (measurable_const.sub measurable_id))
      (B := e) (fun z => by
        change |cap a b e (t-z)| ≤ e
        rw [abs_of_nonneg (cap_nonneg a b e (t-z))]
        exact cap_le he)
      (fun z hz => by
        change cap a b e (t-z) = 0
        exact cap_zero (fun h => hz ⟨by linarith [h.2],by linarith [h.1]⟩))).1
  constructor
  · let s := Icc (t-(b-e)) (t-(a+e))
    have hI : Integrable (s.indicator (fun _ : ℝ => e)) U :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const h₂)
    rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator measurableSet_Icc]
    exact integral_mono hI hc (fun z => by
      change s.indicator (fun _ => e) z ≤ cap a b e (t-z)
      by_cases hz : z ∈ s
      · have hq : t-z ∈ Icc (a+e) (b-e) := ⟨by linarith [hz.2],by linarith [hz.1]⟩
        simp [Set.indicator_of_mem hz, cap_flat he hq]
      · simpa [Set.indicator_of_notMem hz] using cap_nonneg a b e (t-z))
  · let s := Ioc (t-b) (t-a)
    have hI : Integrable (s.indicator (fun _ : ℝ => e)) U :=
      (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const h₃)
    rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator measurableSet_Ioc]
    exact integral_mono hc hI (fun z => by
      change cap a b e (t-z) ≤ s.indicator (fun _ => e) z
      by_cases hz : z ∈ s
      · simpa [Set.indicator_of_mem hz] using (cap_le (a := a) (b := b) (x := t-z) he)
      · have hq : t-z ∉ Ioo a b := fun h => hz ⟨by linarith [h.2],by linarith [h.1]⟩
        simp [Set.indicator_of_notMem hz, cap_zero hq])

theorem cap_integral_bracket {a b e : ℝ} (he : 0 ≤ e) (hab : a+e ≤ b-e) :
    (b-a-2*e)*e ≤ (∫ z, cap a b e z) ∧ (∫ z, cap a b e z) ≤ (b-a)*e := by
  let l := Icc (a+e) (b-e)
  let u := Icc a b
  have hi₁ : Integrable (l.indicator (fun _ : ℝ => e)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))
  have hi₂ : Integrable (u.indicator (fun _ : ℝ => e)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))
  have hu : ∀ z : ℝ, ‖cap a b e z‖ ≤ u.indicator (fun _ : ℝ => e) z := by
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (cap_nonneg _ _ _ _)]
    by_cases hz : z ∈ u
    · simpa [Set.indicator_of_mem hz] using (cap_le (a := a) (b := b) (x := z) he)
    · simp [Set.indicator_of_notMem hz, cap_zero (fun h => hz ⟨h.1.le,h.2.le⟩)]
  have hi := hi₂.mono' (cap_lipschitz a b e).continuous.aestronglyMeasurable (.of_forall hu)
  have hl := integral_mono hi₁ hi (fun z => by
    by_cases hz : z ∈ l
    · simp [Set.indicator_of_mem hz, cap_flat he hz]
    · simp [Set.indicator_of_notMem hz, cap_nonneg])
  have hu' := integral_mono hi hi₂ (fun z => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (cap_nonneg a b e z)] using hu z)
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le hab] at hl
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (show a ≤ b by linarith)] at hu'
  exact ⟨by convert hl using 1; ring, hu'⟩

end ExcursionRamp

namespace ExcursionRamp

theorem windows_from_caps (U : Measure ℝ) (C : ℝ≥0) (c : ℝ) (hc : 0 ≤ c)
    (hU : ∀ a : ℝ, U (Icc a (a+1)) ≤ (C:ℝ≥0∞))
    (hlim : ∀ a b e : ℝ, 0 < e → a+e ≤ b-e →
      Tendsto (ExcursionSmooth.smooth U (cap a b e)) atTop (𝓝 (c * ∫ z, cap a b e z)))
    (d : ℝ) (hd : 0 < d) :
    Tendsto (fun t => U.real (Ioc t (t+d))) atTop (𝓝 (d*c)) := by
  have hfin (a b : ℝ) : U (Icc a b) ≠ ⊤ := by
    obtain ⟨M,hM⟩ := ExcursionWindowCap.bounded_width U C hU (b-a)
    have h := (hM a).trans_lt ENNReal.coe_lt_top
    simpa only [add_sub_cancel] using h.ne
  have hfin' (a b : ℝ) : U (Ioc a b) ≠ ⊤ :=
    ((measure_mono Ioc_subset_Icc_self).trans_lt (lt_top_iff_ne_top.2 (hfin a b))).ne
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro L hL
    obtain ⟨e,he,he'⟩ := exists_between (show 0 < min (d/2) ((d*c-L)/(2*(c+1))) from
      lt_min (by positivity) (div_pos (sub_pos.mpr hL) (by positivity)))
    have hshape : -d+e ≤ 0-e := by linarith [(lt_min_iff.mp he').1]
    have hnum : L < c*(d - 2*e) := by
      have hh := (lt_div_iff₀ (show 0 < 2*(c+1) by positivity)).mp (lt_min_iff.mp he').2
      nlinarith
    have hval : L*e < c * ∫ z, cap (-d) 0 e z := by
      have hm := mul_lt_mul_of_pos_right hnum he
      have hl := mul_le_mul_of_nonneg_left (cap_integral_bracket he.le hshape).1 hc
      simp only [zero_sub, neg_neg] at hl
      nlinarith
    filter_upwards [(tendsto_order.1 (hlim (-d) 0 e he hshape)).1 _ hval] with t ht
    have hh := (cap_int_bracket U he.le (hfin (t-0) (t-(-d)))
      (hfin _ _) (hfin' _ _)).2
    simp only [sub_zero, sub_neg_eq_add] at hh
    exact lt_of_mul_lt_mul_right (ht.trans_le hh) he.le
  · intro L hL
    obtain ⟨e,he,he'⟩ := exists_between (show 0 < (L-d*c)/(2*(c+1)) from
      div_pos (sub_pos.mpr hL) (by positivity))
    have hshape : (-d-e)+e ≤ e-e := by linarith
    have hnum : c*(d+2*e) < L := by
      have hh := (lt_div_iff₀ (show 0 < 2*(c+1) by positivity)).mp he'
      nlinarith
    have hval : c * (∫ z, cap (-d-e) e e z) < L*e := by
      have hm := mul_lt_mul_of_pos_right hnum he
      have hl := mul_le_mul_of_nonneg_left (cap_integral_bracket he.le hshape).2 hc
      nlinarith
    filter_upwards [(tendsto_order.1 (hlim (-d-e) e e he hshape)).2 _ hval] with t ht
    have hh := (cap_int_bracket U he.le (hfin (t-e) (t-(-d-e)))
      (hfin _ _) (hfin' _ _)).1
    have hleft : t-(e-e)=t := by ring
    have hright : t-((-d-e)+e)=t+d := by ring
    rw [hleft,hright] at hh
    have hmass : U.real (Ioc t (t+d)) ≤ U.real (Icc t (t+d)) :=
      ENNReal.toReal_mono (hfin _ _) (measure_mono Ioc_subset_Icc_self)
    exact lt_of_mul_lt_mul_right ((mul_le_mul_of_nonneg_right hmass he.le).trans_lt
      (hh.trans_lt ht)) he.le

end ExcursionRamp
