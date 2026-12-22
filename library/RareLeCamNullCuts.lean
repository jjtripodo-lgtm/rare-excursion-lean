module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareLeCamQuantization

/-- Simultaneously avoid the atoms of all coordinates of a finite family. -/
theorem exists_common_null_cut {Ω J : Type*} [MeasurableSpace Ω] [Finite J]
    (ν : Measure Ω) [IsFiniteMeasure ν] (g : J → Ω → ℝ)
    (hg : ∀ j, Measurable (g j)) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, ∀ j, ν {ω | g j ω = x} = 0 := by
  classical
  let bad : J → Set ℝ := fun j => {x | ν {ω | g j ω = x} ≠ 0}
  have hc (j : J) : (bad j).Countable := by
    let B : ℝ → Set Ω := fun x => {ω | g j ω = x}
    have hm (x : ℝ) : MeasurableSet (B x) := measurableSet_eq_fun (hg j) measurable_const
    have hd : Pairwise (Function.onFun Disjoint B) := by
      intro x y hneq
      rw [Function.onFun, disjoint_left]
      intro ω hx hy
      exact hneq (hx.symm.trans hy)
    simpa only [bad, pos_iff_ne_zero] using
      (Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν) hm hd)
  have hu : (⋃ j, bad j).Countable := countable_iUnion hc
  have hh := measure_sdiff_null (s := Ioo a b) (Set.Countable.measure_zero hu volume)
  have hp : 0 < volume (Ioo a b) := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  rw [← hh] at hp
  obtain ⟨x,hx,hy⟩ := nonempty_of_measure_ne_zero hp.ne'
  refine ⟨x,hx,fun j => ?_⟩
  by_contra h
  exact hy (mem_iUnion.2 ⟨j,h⟩)
end RareLeCamQuantization
