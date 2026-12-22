module

public import ExcursionHeadlinePolynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace ExcursionHeadlineConstants
open ExcursionPerpetuityAtRoot

theorem sin_noninteger {κ : ℝ} {n : ℕ} (hlo : (n:ℝ) < κ) (hhi : κ < (n:ℝ)+1) :
    Real.sin (Real.pi*κ) ≠ 0 := by
  intro h
  obtain ⟨d,hd⟩ := Real.sin_eq_zero_iff.mp h
  have he : (d:ℝ) = κ := mul_right_cancel₀ Real.pi_ne_zero (by simpa only [mul_comm] using hd)
  have h₀ : (n:ℤ) < d := by exact_mod_cast (he ▸ hlo : (n:ℝ) < (d:ℝ))
  have h₁ : d < (n:ℤ)+1 := by exact_mod_cast (he ▸ hhi : (d:ℝ) < (n:ℝ)+1)
  omega

theorem normalized_nonzero_iff {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A ρ) (hd : ∀ n, Measure.map (A n) ρ = Measure.map (A 0) ρ)
    (hnot : ¬ (A 0 =ᵐ[ρ] fun _ => (1 : ℝ)))
    {κ : ℝ} (hk : 0 < κ) (hkI : Integrable (fun x => (A 0 x)^κ) ρ)
    (hr : (∫ x, (A 0 x)^κ ∂ρ) = 1)
    (c : ℝ) (hc : c ≠ 0) :
    let L := fun x => (A 0 x)^κ * Real.log (A 0 x)
    let Δ := ∫ x, ExcursionIncrement.inc κ (perpetuity A x-1) ∂ρ
    (if Integrable L ρ then c*Δ^2 / (κ * ∫ x, L x ∂ρ) else 0) ≠ 0 ↔ Integrable L ρ := by
  dsimp only
  by_cases hL : Integrable (fun x => (A 0 x)^κ * Real.log (A 0 x)) ρ
  · rw [ite_eq_left hL]
    have hδ := (delta_positive ρ A hA ha hi hd hnot hk hkI hr).2
    have hμ := (actual_tilted_mean ρ A (hA 0) (ha 0) hnot hk hkI hr).1 hL
    exact iff_of_true (div_ne_zero (mul_ne_zero hc (pow_ne_zero _ hδ.ne'))
      (mul_ne_zero hk.ne' hμ.ne')) hL
  · rw [ite_eq_right hL]
    simp [hL]

theorem root_classification {κ : ℝ} (hk : 0 < κ) :
    let n := ⌈κ⌉₊ - 1
    ((n+1:ℕ):ℝ) = κ ∨ (n:ℝ) < κ ∧ κ < (n:ℝ)+1 := by
  dsimp only
  have hn0 : ⌈κ⌉₊ ≠ 0 := ne_of_gt (Nat.ceil_pos.mpr hk)
  obtain ⟨hlo,hhi⟩ := (Nat.ceil_eq_iff hn0).mp (show ⌈κ⌉₊ = ⌈κ⌉₊ from rfl)
  have hn : ⌈κ⌉₊ - 1 + 1 = ⌈κ⌉₊ := by omega
  rw [hn]
  rcases eq_or_lt_of_le hhi with he | ht
  · exact Or.inl he.symm
  · right
    refine ⟨hlo,?_⟩
    exact lt_of_lt_of_eq ht (by exact_mod_cast hn.symm)

end ExcursionHeadlineConstants
