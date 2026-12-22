module

public import ExcursionNonlinearStationary
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Matrix
namespace ExcursionMatrixPath

noncomputable def transfer (s a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 0 then (if j = 0 then 1 else s) else (if j = 0 then s*a else a)

noncomputable def stepState (s : ℝ) (A : ℕ → ℝ)
    (v : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => v
  | n+1 => (transfer s (A n)).mulVec (stepState s A v n)

noncomputable def ratio (s : ℝ) (v : Fin 2 → ℝ) : ℝ := s*v 1/v 0

theorem step_coords (s a : ℝ) (v : Fin 2 → ℝ) :
    (transfer s a).mulVec v 0 = v 0 + s*v 1 ∧
    (transfer s a).mulVec v 1 = s*a*v 0+a*v 1 := by
  simp [transfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem positive_state {s : ℝ} (hs : 0 ≤ s) (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n)
    (v : Fin 2 → ℝ) (hv : 0 < v 0) (hw : 0 ≤ v 1) (n : ℕ) :
    0 < stepState s A v n 0 ∧ 0 ≤ stepState s A v n 1 := by
  induction n with
  | zero => exact ⟨hv,hw⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := step_coords s (A n) (stepState s A v n)
    change 0 < (transfer s (A n)).mulVec _ 0 ∧ 0 ≤ (transfer s (A n)).mulVec _ 1
    rw [h₁,h₂]
    exact ⟨add_pos_of_pos_of_nonneg ih.1 (mul_nonneg hs ih.2),
      add_nonneg (mul_nonneg (mul_nonneg hs (hA n)) ih.1.le) (mul_nonneg (hA n) ih.2)⟩

theorem one_step {s a : ℝ} (hs : 0 ≤ s) (v : Fin 2 → ℝ)
    (hv : 0 < v 0) (hw : 0 ≤ v 1) :
    let y := ratio s v
    let w := (transfer s a).mulVec v
    w 0 = v 0*(1+y) ∧ ratio s w = a*(s^2+y)/(1+y) := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := step_coords s a v
  have hpos : 0 < v 0 + s * v 1 := add_pos_of_pos_of_nonneg hv (mul_nonneg hs hw)
  constructor
  · rw [h₁, ratio]
    field_simp [hv.ne']
  · unfold ratio
    rw [h₁,h₂]
    have hden : (1 + s*v 1/v 0) ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hs hw) hv.le)).ne'
    field_simp [hv.ne', hpos.ne', hden]

theorem first_coordinate_log {s : ℝ} (hs : 0 ≤ s)
    (A : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i)
    (v : Fin 2 → ℝ) (hv : 0 < v 0) (hw : 0 ≤ v 1) (n : ℕ) :
    Real.log (stepState s A v n 0) = Real.log (v 0) +
      ∑ i ∈ Finset.range n, Real.log (1 + ratio s (stepState s A v i)) := by
  induction n with
  | zero => simp [stepState]
  | succ n ih =>
    obtain ⟨hpos,hback⟩ := positive_state hs A hA v hv hw n
    have hratio : 0 ≤ ratio s (stepState s A v n) :=
      div_nonneg (mul_nonneg hs hback) hpos.le
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    change Real.log ((transfer s (A n)).mulVec _ 0) = _
    rw [(one_step (a := A n) hs _ hpos hback).1,
      Real.log_mul hpos.ne' (by linarith : (1 + ratio s (stepState s A v n)) ≠ 0)]

end ExcursionMatrixPath

namespace ExcursionMatrixPath

noncomputable def product (s : ℝ) (A : ℕ → ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n+1 => transfer s (A n) * product s A n

theorem stepState_eq_product (s : ℝ) (A : ℕ → ℝ) (v : Fin 2 → ℝ) (n : ℕ) :
    stepState s A v n = (product s A n).mulVec v := by
  induction n with
  | zero => simp [stepState, product]
  | succ n ih => simp only [stepState, product, ih, Matrix.mulVec_mulVec]

noncomputable def matrixMass (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ i, ∑ j, M i j

theorem mass_eq_output (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixMass M = M.mulVec (fun _ => 1) 0 + M.mulVec (fun _ => 1) 1 := by
  simp [matrixMass, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem product_mass_log {s : ℝ} (hs : 0 < s)
    (A : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i) (n : ℕ) :
    let R := fun i => ratio s (stepState s A (fun _ => 1) i)
    Real.log (matrixMass (product s A n)) =
      (∑ i ∈ Finset.range n, Real.log (1+R i)) + Real.log (1+R n/s) := by
  dsimp only
  let v : Fin 2 → ℝ := fun _ => 1
  let w := stepState s A v n
  have hw := positive_state hs.le A hA v zero_lt_one zero_le_one n
  have hh := first_coordinate_log hs.le A hA v zero_lt_one zero_le_one n
  have hmass : matrixMass (product s A n) = w 0 * (1 + ratio s w / s) := by
    rw [mass_eq_output, ← stepState_eq_product]
    change w 0 + w 1 = _
    unfold ratio
    have hw0 : w 0 ≠ 0 := hw.1.ne'
    field_simp [hs.ne',hw0]
  rw [hmass, Real.log_mul hw.1.ne']
  · change Real.log (stepState s A v n 0) + _ = _
    rw [hh]
    simp [v,w]
  · have h : 0 ≤ ratio s w / s :=
      div_nonneg (div_nonneg (mul_nonneg hs.le hw.2) hw.1.le) hs.le
    linarith

theorem terminal_ratio {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (A : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i) (n : ℕ) :
    ratio s (stepState s A (fun _ => 1) (n+1)) ≤ A n := by
  let w := stepState s A (fun _ => 1) n
  obtain ⟨hu,hv⟩ := positive_state hs.le A hA (fun _ => 1) zero_lt_one zero_le_one n
  change ratio s ((transfer s (A n)).mulVec w) ≤ A n
  rw [(one_step hs.le w hu hv).2]
  have hr : 0 ≤ ratio s w := div_nonneg (mul_nonneg hs.le hv) hu.le
  apply (div_le_iff₀ (by linarith)).2
  have h₀ : s^2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h₀ (hA n)]

end ExcursionMatrixPath
