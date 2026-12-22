module

public import RareOriginalExtremeRisk
public import RareRawGaussianMinimax
public import RareGaussianExtreme

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareRandomizedRiskTransfer RareGaussianRisk

theorem gaussian_original_extreme_from_fixed {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q b c : ℝ} (hq : 0≤q) (hq1 : q<1) (hb : 0<b) (hbc : b≤c)
    (ρ : ℝ → ℝ) (ρp : ∀ᶠ a in 𝓝[>] (0:ℝ), 0<ρ a)
    (ρ0 : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 0)) (n : ℝ → ℕ)
    {I : ℝ} (hI : 0 < I)
    (hfixed : ∀ T > 0, ∀ m : ℝ → ℕ,
      Tendsto (fun a => (m a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 T) →
      Tendsto (fun a => value (Measure.pi (fun _ : Fin (m a) => μ))
        (fun t : Icc b c => originalObservationLaw μ ν q a (m a) t))
        (𝓝[>] (0:ℝ)) (𝓝 (2 * normalTail (b*Real.sqrt (T*I)/2)))) :
    let R := fun a m => value (Measure.pi (fun _ : Fin m => μ))
      (fun t : Icc b c => originalObservationLaw μ ν q a m t)
    ((Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 0)) →
      Tendsto (fun a => R a (n a)) (𝓝[>] (0:ℝ)) (𝓝 1)) ∧
    ((Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) atTop) →
      Tendsto (fun a => R a (n a)) (𝓝[>] (0:ℝ)) (𝓝 0)) := by
  let d := b*Real.sqrt I/2
  let r (T : ℝ) := 2*normalTail (d*Real.sqrt T)
  have hd : 0<d := div_pos (mul_pos hb (Real.sqrt_pos.2 hI)) (by norm_num)
  have hf (T : ℝ) (hT : 0<T) :
      Tendsto (fun a => value (Measure.pi (fun _ : Fin (⌊T/ρ a⌋₊) => μ))
        (fun t : Icc b c => originalObservationLaw μ ν q a ⌊T/ρ a⌋₊ t))
        (𝓝[>] (0:ℝ)) (𝓝 (r T)) := by
    have ee : r T = 2*normalTail (b*Real.sqrt (T*I)/2) := by
      unfold r d
      rw [Real.sqrt_mul hT.le]
      congr 2
      ring
    rw [ee]
    exact hfixed T hT _ (floor_exposure ρ ρp ρ0 hT.le)
  obtain ⟨h₁,h₂⟩ := original_extreme_to_fixed μ ν hq hq1 hb hbc ρ ρp n r hf
  exact ⟨fun hn => h₁ hn (gaussian_error_small_exposure d),
    fun hn => h₂ hn (gaussian_error_large_exposure hd)⟩

end RarePhysicalFamilyApprox
