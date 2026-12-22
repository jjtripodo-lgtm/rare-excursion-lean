module

public import ExcursionTailTransfer
public import ExcursionStationaryExchange

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ExcursionStationaryTail

theorem scaled_shifted_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Ω → ℝ)
    (mX : Measurable X) (mY : Measurable Y)
    {p κ t η u C : ℝ} (hp : 0 < p) (ht : 0 < t) (hη : 0 < η)
    (hC : 0 ≤ C)
    (hgap : (∫⁻ ω, ENNReal.ofReal (|X ω-Y ω|^p) ∂μ) ≤
      ENNReal.ofReal (C*t^κ)) :
    (μ {ω | u+η < X ω}).toReal / t^κ ≤
      (μ {ω | u < Y ω}).toReal / t^κ + C / η^p := by
  have ht' : 0 < t^κ := Real.rpow_pos_of_pos ht _
  have hη' : 0 < η^p := Real.rpow_pos_of_pos hη _
  have hb := (ExcursionTailTransfer.shifted_tail μ X Y mX mY (u := u) hp hη).trans
    (add_le_add_right (ENNReal.div_le_div_right hgap _) _)
  have hdiv : ENNReal.ofReal (C*t^κ) / ENNReal.ofReal (η^p) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hη').ne'
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hdiv⟩) hb
  rw [ENNReal.toReal_add (measure_ne_top _ _) hdiv, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (mul_nonneg hC ht'.le), ENNReal.toReal_ofReal hη'.le] at hr
  apply (div_le_div_of_nonneg_right hr ht'.le).trans_eq
  rw [add_div]
  congr 1
  field_simp

/-- The law of the stationary variable is only used to identify its tail with the
first marginal of each fresh coupling; no stationary limit is an input. -/
theorem stationary_tail {α Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {l : Filter α}
    (t : α → ℝ) (X : α → Ω → ℝ) (V W : ℕ → α → Ω → ℝ)
    (profile : ℕ → ℝ → ℝ) (limit : ℝ → ℝ) (C : ℕ → ℝ)
    {p κ x : ℝ} (hp : 0 < p) (hx : 0 < x)
    (ht : ∀ᶠ a in l, 0 < t a)
    (mV : ∀ n a, Measurable (V n a)) (mW : ∀ n a, Measurable (W n a))
    (hC : ∀ n, 0 ≤ C n) (hC0 : Tendsto C atTop (𝓝 0))
    (hstationary : ∀ n y, ∀ᶠ a in l,
      μ {ω | y < V n a ω} = μ {ω | y < X a ω})
    (hgap : ∀ n, ∀ᶠ a in l,
      (∫⁻ ω, ENNReal.ofReal (|V n a ω-W n a ω|^p) ∂μ) ≤
        ENNReal.ofReal (C n * (t a)^κ))
    (hlim : ContinuousAt limit x)
    (hfixed : ∀ n y, 0 < y →
      Tendsto (fun a => (μ {ω | y < W n a ω}).toReal / (t a)^κ) l (𝓝 (profile n y)))
    (hprofile : ∀ y, 0 < y → Tendsto (fun n => profile n y) atTop (𝓝 (limit y))) :
    Tendsto (fun a => (μ {ω | x < X a ω}).toReal / (t a)^κ) l (𝓝 (limit x)) := by
  refine ExcursionStationaryExchange.threshold_exchange _ _ profile limit
    (fun η n => C n / η^p) hx hlim hfixed hprofile ?_ ?_
  · intro η _
    simpa using hC0.div_const (η^p)
  · intro η hη _ n
    filter_upwards [ht, hgap n, hstationary n x] with a ha hg hs
    have h₁ := scaled_shifted_tail μ (W n a) (V n a) (mW n a) (mV n a)
      (u := x) hp ha hη (hC n) (by simpa only [abs_sub_comm] using hg)
    have h₂ := scaled_shifted_tail μ (V n a) (W n a) (mV n a) (mW n a)
      (u := x-η) hp ha hη (hC n) hg
    rw [hs] at h₁
    rw [sub_add_cancel, hs] at h₂
    exact ⟨sub_le_iff_le_add.mpr h₁, h₂⟩

end ExcursionStationaryTail
