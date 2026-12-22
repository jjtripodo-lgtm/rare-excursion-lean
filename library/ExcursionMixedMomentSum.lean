module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ExcursionMixedMomentSum

private theorem rpow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hn : ∀ i, 0 ≤ f i) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i)^p ≤ ∑ i ∈ s, (f i)^p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp.ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (hn i) (Finset.sum_nonneg fun j _ => hn j) hp.le hp1).trans
      (add_le_add_right ih _)

/-- Uniform bound in the finite-length moment problem; the functions can change
with depth, so no limiting change of measure or tilted probability space is needed. -/
theorem geom_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℝ} (hp : 0 < p) {r : ℝ≥0∞} (hr : r < 1)
    (F : ℕ → ℕ → Ω → ℝ)
    (hM : ∀ n i, Measurable (F n i)) (hn : ∀ n i a, 0 ≤ F n i a)
    (hP : ∀ n i, i < n → (∫⁻ x, ENNReal.ofReal ((F n i x)^p) ∂μ) ≤ r^i) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n,
      (∫⁻ x, ENNReal.ofReal ((∑ i ∈ Finset.range n, F n i x)^p) ∂μ) ≤ C := by
  rcases le_total p 1 with h | h
  · refine ⟨(1-r)⁻¹, ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr), fun n => ?_⟩
    calc
      _ ≤ ∫⁻ x, ∑ i ∈ Finset.range n, ENNReal.ofReal ((F n i x)^p) ∂μ := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (hn n i x) p)]
        exact ENNReal.ofReal_le_ofReal (rpow_sum_le _ _ (fun i => hn n i x) p hp h)
      _ = ∑ i ∈ Finset.range n, (∫⁻ x, ENNReal.ofReal ((F n i x)^p) ∂μ) := by
        rw [lintegral_finsetSum' _ (fun i _ => ((hM n i).pow_const p).ennreal_ofReal.aemeasurable)]
      _ ≤ ∑ i ∈ Finset.range n, r^i := Finset.sum_le_sum (fun i hi => hP n i (Finset.mem_range.mp hi))
      _ ≤ _ := by
        rw [← ENNReal.tsum_geometric]
        exact sum_le_tsum _
  · let q : ℝ≥0∞ := ENNReal.ofReal p
    have hq1 : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal h
    have hq0 : q ≠ 0 := by simp [q,hp]
    have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
    have hqR : q.toReal = p := ENNReal.toReal_ofReal hp.le
    let u : ℝ≥0∞ := r^(1/p)
    have hu : u < 1 := ENNReal.rpow_lt_one hr (by positivity)
    let K : ℝ≥0∞ := (1-u)⁻¹
    have hKt : K < ⊤ := ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hu)
    refine ⟨K^p, ENNReal.rpow_lt_top_of_nonneg hp.le hKt.ne, fun n => ?_⟩
    have hnorm (g : Ω → ℝ) (mg : Measurable g) (ng : ∀ x, 0 ≤ g x) :
        eLpNorm g q μ = (∫⁻ x, ENNReal.ofReal ((g x)^p) ∂μ)^(1/p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt mg.aestronglyMeasurable,hqR]
      congr 1
      apply lintegral_congr
      intro x
      rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (ng x), ENNReal.ofReal_rpow_of_nonneg (ng x) hp.le]
    have hf (i : ℕ) (hi : i < n) : eLpNorm (F n i) q μ ≤ u^i := by
      dsimp only [u]
      rw [hnorm _ (hM n i) (hn n i), ← ENNReal.rpow_mul_natCast,
        mul_comm (1/p), ENNReal.rpow_natCast_mul]
      exact ENNReal.rpow_le_rpow (hP n i hi) (by positivity)
    let G : Ω → ℝ := fun x => ∑ i ∈ Finset.range n, F n i x
    have hG : Measurable G := Finset.measurable_sum _ (fun i _ => hM n i)
    have hGn : ∀ x, 0 ≤ G x := fun x => Finset.sum_nonneg (fun i _ => hn n i x)
    have hb : eLpNorm G q μ ≤ K := by
      have hb1 : eLpNorm G q μ ≤ ∑ i ∈ Finset.range n, eLpNorm (F n i) q μ := by
        have hG_eq : G = ∑ i ∈ Finset.range n, F n i := by ext x; simp [G,Finset.sum_apply]
        rw [hG_eq]
        exact
          (eLpNorm_sum_le (μ := μ) (f := F n) (s := Finset.range n) hq1)
      refine hb1.trans ((Finset.sum_le_sum (fun i hi => hf i (Finset.mem_range.mp hi))).trans ?_)
      dsimp only [K]
      rw [← ENNReal.tsum_geometric]
      exact sum_le_tsum _
    rw [hnorm G hG hGn] at hb
    have ht := ENNReal.rpow_le_rpow hb hp.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at ht
    exact ht

end ExcursionMixedMomentSum
end
