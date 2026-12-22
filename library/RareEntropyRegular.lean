module

public import RareEntropyDrift
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace RareEntropyRegular

theorem quadratic_constant {q m₂ : ℝ} (hq : 0 < q) (hq1 : q < 1) (hm₂ : m₂ < 1) :
    let m := q/(1-q)
    let u := m₂*(1+2*m)/(1-m₂)
    (1:ℝ)/2 - (2-q)/(1-q) + ((1-q)/q)^2 * (q/(1-q)*(m+u)+u/2) =
      (1+q)*(m₂-q^2)/(2*q^2*(1-q)*(1-m₂)) := by
  dsimp only
  field_simp [hq.ne', (sub_pos.mpr hq1).ne', (sub_pos.mpr hm₂).ne']
  ring

theorem reg_first_moment_exact {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → ℝ)
    (hW : Integrable W μ) {t r : ℝ}
    (hR : Integrable (fun w => W w * (1+W w)/(1+t*W w)) μ)
    (hWn : ∀ w, 0 ≤ W w) (ht : 0 ≤ t) (hr : r < 1)
    (hstationary : (∫ w, W w ∂μ) = r * ∫ w, (1+W w)/(1+t*W w) ∂μ) :
    (∫ w, W w ∂μ) = r/(1-r) -
      t*(r/(1-r))*(∫ w, W w*(1+W w)/(1+t*W w) ∂μ) := by
  let R : Ω → ℝ := fun w => W w*(1+W w)/(1+t*W w)
  have heq (w : Ω) : (1+W w)/(1+t*W w) = 1+W w-t*R w := by
    have hp : 0 < 1+t*W w := by linarith [mul_nonneg ht (hWn w)]
    apply eq_sub_iff_add_eq.mpr
    dsimp [R]
    rw [← mul_div_assoc,← add_div]
    exact (div_eq_iff hp.ne').2 (by ring)
  simp_rw [heq] at hstationary
  have hS := integral_sub ((integrable_const (1:ℝ)).add hW) (hR.const_mul t)
  have hA := integral_add (integrable_const (1:ℝ)) hW
  simp only [Pi.add_apply] at hS
  rw [hS, hA, integral_const_mul] at hstationary
  simp at hstationary
  field_simp [(sub_pos.mpr hr).ne']
  linarith only [hstationary]

theorem actual_normalized_first_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℕ → Ω → ℝ)
    (hBm : ∀ j, Measurable (B j)) (hBn : ∀ j w, 0 ≤ B j w)
    (hi : iIndepFun B μ) (hd : ∀ j, Measure.map (B j) μ = Measure.map (B 0) μ)
    (hBi : Integrable (B 0) μ) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    let W : Ω → ℝ := fun w => ExcursionNonlinearStationary.limit t (fun j => B (j+1) w) / t
    let r := ∫ w, B 0 w ∂μ
    Integrable W μ ∧ (∀ w, 0 ≤ W w) ∧
      (∫ w, W w ∂μ) = r * ∫ w, (1+W w)/(1+t*W w) ∂μ := by
  dsimp only
  let V : Ω → ℝ := fun w => ExcursionNonlinearStationary.limit t (fun j => B (j+1) w)
  let W : Ω → ℝ := fun w => V w / t
  let r := ∫ w, B 0 w ∂μ
  have htc : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  obtain ⟨hVi,hV⟩ := RareEntropyDrift.stationary_first_moment μ B hBm hBn hi hd hBi htc
  change Integrable V μ at hVi
  change (∫ w, V w ∂μ) = r * ∫ w, (t+V w)/(1+V w) ∂μ at hV
  have hWi : Integrable W μ := hVi.div_const _
  have hWn (w) : 0 ≤ W w := div_nonneg
    (ExcursionNonlinearStationary.limit_nonneg htc _ (fun i => hBn _ w)) ht.1.le
  refine ⟨hWi,hWn,?_⟩
  change (∫ w, V w / t ∂μ) = r * ∫ w, (1+W w)/(1+t*W w) ∂μ
  have heq (w : Ω) : (t+V w)/(1+V w) = t*((1+W w)/(1+t*W w)) := by
    have he : t*W w = V w := by
      dsimp [W]
      rw [mul_comm, div_mul_cancel₀ _ ht.1.ne']
    rw [← mul_div_assoc, mul_add,mul_one,he]
  simp_rw [heq, integral_const_mul] at hV
  rw [integral_div,hV]
  field_simp [ht.1.ne']

end RareEntropyRegular
