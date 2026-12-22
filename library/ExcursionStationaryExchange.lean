module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

open Filter
open scoped Topology

namespace ExcursionStationaryExchange

/-- Two-stage convergence with a spatial threshold slack. No interchanging limits. -/
theorem threshold_exchange {α : Type*} {l : Filter α} {x : ℝ}
    (stationary : α → ℝ) (forced : ℕ → ℝ → α → ℝ)
    (profile : ℕ → ℝ → ℝ) (limit : ℝ → ℝ) (err : ℝ → ℕ → ℝ)
    (hx : 0 < x)
    (hlim : ContinuousAt limit x)
    (hfixed : ∀ n y, 0 < y → Tendsto (forced n y) l (𝓝 (profile n y)))
    (hprofile : ∀ y, 0 < y → Tendsto (fun n => profile n y) atTop (𝓝 (limit y)))
    (herr : ∀ η, 0 < η → Tendsto (err η) atTop (𝓝 0))
    (hcompare : ∀ η, 0 < η → η < x → ∀ n, ∀ᶠ t in l,
      forced n (x+η) t - err η n ≤ stationary t ∧
        stationary t ≤ forced n (x-η) t + err η n) :
    Tendsto stationary l (𝓝 (limit x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε/4 := by linarith
  obtain ⟨δ, hδ, hmod⟩ := Metric.continuousAt_iff.mp hlim (ε/4) hε4
  let η := min δ x / 2
  have hη : 0 < η := div_pos (lt_min hδ hx) (by norm_num)
  have hηδ : η < δ := by
    dsimp [η]
    linarith [min_le_left δ x]
  have hηx : η < x := by
    dsimp [η]
    linarith [min_le_right δ x]
  have hp : 0 < x+η := by linarith
  have hm : 0 < x-η := by linarith
  have hmodp : |limit (x+η) - limit x| < ε/4 := by
    rw [← Real.dist_eq]
    apply hmod
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη]
    exact hηδ
  have hmodm : |limit (x-η) - limit x| < ε/4 := by
    rw [← Real.dist_eq]
    apply hmod
    rw [Real.dist_eq, show x - η - x = -η by ring, abs_neg, abs_of_pos hη]
    exact hηδ
  have e₁ := Metric.tendsto_nhds.mp (hprofile (x+η) hp) _ hε4
  have e₂ := Metric.tendsto_nhds.mp (hprofile (x-η) hm) _ hε4
  have e₃ := Metric.tendsto_nhds.mp (herr η hη) _ hε4
  obtain ⟨n, hn₁, hn₂, hn₃⟩ := (e₁.and (e₂.and e₃)).exists
  have f₁ := Metric.tendsto_nhds.mp (hfixed n (x+η) hp) _ hε4
  have f₂ := Metric.tendsto_nhds.mp (hfixed n (x-η) hm) _ hε4
  filter_upwards [hcompare η hη hηx n, f₁, f₂] with t hcmp ht₁ ht₂
  simp only [Real.dist_eq, sub_zero] at hn₁ hn₂ hn₃ ht₁ ht₂ ⊢
  rw [abs_lt] at hn₁ hn₂ hn₃ ht₁ ht₂ hmodp hmodm ⊢
  constructor
  · linarith [hcmp.1, hn₁.1, hn₃.2, ht₁.1, hmodp.1]
  · linarith [hcmp.2, hn₂.2, hn₃.2, ht₂.2, hmodm.2]

end ExcursionStationaryExchange
