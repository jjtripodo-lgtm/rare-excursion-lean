module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal
namespace ExcursionRenewalEquation
noncomputable section
def tail (μ : Measure ℝ) (z : ℝ) : ℝ≥0∞ := μ (Ioi (Real.exp z))
def scaled (μ : Measure ℝ) (κ z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (κ*z)) * tail μ z
def density (κ : ℝ) (a : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal ((a:ℝ)^κ)
def lower (z : ℝ) : Set (ℝ≥0 × ℝ) := {q | Real.exp z < (q.1:ℝ)*q.2}
def slab (z : ℝ) : Set (ℝ≥0 × ℝ) :=
  {q | (q.1:ℝ)*q.2 ≤ Real.exp z ∧ Real.exp z < 1+(q.1:ℝ)*q.2}
def forcing (ν : Measure ℝ≥0) (μ : Measure ℝ) (κ z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (κ*z)) * (ν.prod μ) (slab z)
theorem tail_meas (μ : Measure ℝ) : Measurable (tail μ) := by
  apply Antitone.measurable
  intro x y h
  exact measure_mono (Ioi_subset_Ioi ((Real.exp_le_exp).2 h))
theorem section_identity (μ : Measure ℝ) {κ : ℝ} (hk : 0 < κ) (z : ℝ) (a : ℝ≥0) :
    density κ a * scaled μ κ (z - Real.log a) =
      ENNReal.ofReal (Real.exp (κ*z)) * μ {u | Real.exp z < (a:ℝ)*u} := by
  by_cases h : a = 0
  · subst a
    have he : {u : ℝ | Real.exp z < (↑(0 : ℝ≥0):ℝ)*u} = ∅ := by
      ext u
      simp [not_lt.mpr (Real.exp_pos z).le]
    rw [he, measure_empty, mul_zero]
    simp [density, Real.zero_rpow hk.ne']
  · have ha : 0 < (a:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr h)
    have he : {u : ℝ | Real.exp z < (a:ℝ)*u} = Ioi (Real.exp (z-Real.log a)) := by
      ext u
      simp only [mem_ofPred_eq, mem_Ioi, Real.exp_sub, Real.exp_log ha]
      rw [div_lt_iff₀ ha, mul_comm]
    rw [he]
    unfold scaled density tail
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _),
      Real.rpow_def_of_pos ha, ← Real.exp_add]
    congr 3
    ring
theorem renewal (ν : Measure ℝ≥0) (μ : Measure ℝ) [SFinite μ]
    {κ : ℝ} (hk : 0 < κ)
    (fixed : Measure.map (fun q : ℝ≥0 × ℝ => 1+(q.1:ℝ)*q.2) (ν.prod μ) = μ) (z : ℝ) :
    scaled μ κ z = forcing ν μ κ z +
      ∫⁻ a, scaled μ κ (z-Real.log a) ∂(ν.withDensity (density κ)) := by
  have hp : Measurable (fun q : ℝ≥0 × ℝ => (q.1:ℝ)*q.2) :=
    (measurable_subtype_coe.comp measurable_fst).mul measurable_snd
  have ht : MeasurableSet (Ioi (Real.exp z)) := measurableSet_Ioi
  have hl : MeasurableSet (lower z) := hp ht
  have hs : MeasurableSet (slab z) :=
    (hp measurableSet_Iic).inter ((measurable_const.add hp) ht)
  have hu : (fun q : ℝ≥0 × ℝ => 1+(q.1:ℝ)*q.2) ⁻¹' Ioi (Real.exp z) =
      slab z ∪ lower z := by
    ext q
    change Real.exp z < 1+(q.1:ℝ)*q.2 ↔
      ((q.1:ℝ)*q.2 ≤ Real.exp z ∧ Real.exp z < 1+(q.1:ℝ)*q.2) ∨
      Real.exp z < (q.1:ℝ)*q.2
    constructor
    · intro h
      rcases le_or_gt ((q.1:ℝ)*q.2) (Real.exp z) with hh | hh
      · exact Or.inl ⟨hh,h⟩
      · exact Or.inr hh
    · rintro (⟨_,h⟩ | h) <;> linarith
  have hd : Disjoint (slab z) (lower z) :=
    disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.1 h2
  have hm : tail μ z = (ν.prod μ) (slab z) + (ν.prod μ) (lower z) := by
    unfold tail
    conv_lhs => rw [← fixed]
    have hmp : Measurable (fun q : ℝ≥0 × ℝ => 1+(q.1:ℝ)*q.2) := measurable_const.add hp
    rw [Measure.map_apply hmp ht, hu, measure_union hd hl]
  have hden : Measurable (density κ) := (measurable_subtype_coe.pow_const κ).ennreal_ofReal
  have hz : Measurable (fun a : ℝ≥0 => z - Real.log (a:ℝ)) :=
    measurable_const.sub (Real.measurable_log.comp measurable_subtype_coe)
  have hsc : Measurable (scaled μ κ) :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal).mul (tail_meas μ)
  have hmsc : Measurable (fun a : ℝ≥0 => scaled μ κ (z-Real.log a)) := hsc.comp hz
  rw [lintegral_withDensity_eq_lintegral_mul _ hden hmsc]
  simp only [Pi.mul_apply]
  simp_rw [section_identity μ hk z]
  unfold forcing scaled
  rw [hm, mul_add, Measure.prod_apply hl, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl
end
end ExcursionRenewalEquation
