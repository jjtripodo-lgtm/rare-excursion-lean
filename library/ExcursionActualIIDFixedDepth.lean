module

public import ExcursionIndependentFixedDepth
public import ExcursionIndependentWordMoments
public import ExcursionGoldieOriginalLaw

@[expose] public section

namespace ExcursionMovingTail
open MeasureTheory ProbabilityTheory Filter Set
open RareExcursionComposition ExcursionPerpetuityAtRoot ExcursionRenewalEquation
open scoped Topology Classical

/-- The actual iid fixed-depth tail in manuscript step (3): A's law is
not replaced by a synthetic law and the independent start is its own
affine perpetuity minus one. Includes infinite tilted mean and zero multipliers. -/
theorem actual_iid_fixed_depth_tail {Ω I : Type*}
    [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (A : ℕ → Ω → ℝ) (hM : ∀ j, Measurable (A j)) (hA : ∀ j ω, 0 ≤ A j ω)
    (hi : iIndepFun A ρ) (hd : ∀ j, Measure.map (A j) ρ = Measure.map (A 0) ρ)
    (hnot : ¬ (A 0 =ᵐ[ρ] fun _ => (1 : ℝ))) (κ : ℝ) (hk : 0 < κ)
    (hkI : Integrable (fun ω => (A 0 ω)^κ) ρ) (hroot : (∫ ω, (A 0 ω)^κ ∂ρ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ ω ∂ρ, 0 < A 0 ω → Real.log (A 0 ω) ∈ AddSubgroup.zmultiples c))
    (n : ℕ) (L : Filter I) [L.IsCountablyGenerated] (t : I → ℝ)
    (ht : Tendsto t L (𝓝 0)) (htp : ∀ᶠ i in L, 0 < t i)
    (x : ℝ) (hx : 0 < x) :
    let X := fun ω => perpetuity A ω - 1
    let Δ := ∫ ω, ExcursionIncrement.inc κ (X ω) ∂ρ
    let logTilt := fun ω => (A 0 ω)^κ * Real.log (A 0 ω)
    let C := if Integrable logTilt ρ then Δ / (κ * ∫ ω, logTilt ω ∂ρ) else 0
    Tendsto (fun i => (t i)^(-κ) * ((ρ.prod ρ) {z : Ω × Ω |
      x < forced (fun j => A j z.1) (t i) (t i*X z.2) n}).toReal) L
      (𝓝 (∫ a, C*x^(-κ)*(max (RareExcursionComposition.prod (fun j => A j a) n -
        x*sum (fun j => A j a) n) 0)^κ ∂ρ)) := by
  let X := fun ω => perpetuity A ω - 1
  let Δ := ∫ ω, ExcursionIncrement.inc κ (X ω) ∂ρ
  let logTilt := fun ω => (A 0 ω)^κ * Real.log (A 0 ω)
  let C := if Integrable logTilt ρ then Δ / (κ * ∫ ω, logTilt ω ∂ρ) else 0
  have hXmeas : Measurable X :=
    (ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval hM)).sub measurable_const
  have hXpos : ∀ᵐ ω ∂ρ, 0 ≤ X ω := by
    filter_upwards [ExcursionAffine.ae_affine_identity A hM hA hi hd hnot hk hkI hroot] with ω hw
    change 0 ≤ perpetuity A ω - 1
    rw [hw, add_comm, add_sub_cancel_right]
    exact mul_nonneg (hA 0 ω)
      (tsum_nonneg fun _ => Finset.prod_nonneg fun j _ => hA (j+1) ω)
  have hIk (j : ℕ) : Integrable (fun ω => (A j ω)^κ) ρ := by
    have hm : Measurable (fun y : ℝ => y^κ) := measurable_id.pow_const κ
    apply (integrable_map_measure hm.aestronglyMeasurable (hM j).aemeasurable).1
    rw [hd j]
    exact (integrable_map_measure hm.aestronglyMeasurable (hM 0).aemeasurable).2 hkI
  obtain ⟨hP,hD⟩ := independent_word_moments ρ A κ hk hM hA hi hIk n
  obtain ⟨hTail, K, hK, hCap⟩ := iid_power_tail_and_uniform_bound A hM hA hi hd hnot hk hkI hroot hna
  have hCap' (s : ℝ) (hs : 0 < s) : (ρ {ω | s < X ω}).toReal ≤ K*s^(-κ) := by
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv]
    exact hCap s hs
  exact independent_fixed_depth_tail ρ ρ X hXmeas hXpos A hM hA n L t ht htp
    x κ C K hx hk hK.le hTail hCap' hP hD
end ExcursionMovingTail
