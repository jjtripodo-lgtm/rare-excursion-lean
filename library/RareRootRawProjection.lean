module

public import RareRawStationaryProjectionLimit
public import RareEmissionLp

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace RarePhysicalFamilyApprox
open RareBlockBudgets RareStationaryStripBounds

theorem critical_block_exposure_zero :
    Tendsto (fun a => (block a:ℝ)*RareCriticalInnovation.ρ a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hlim : Tendsto (fun a : ℝ => 2*(a^2*(ℓ a)^6)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_two, Real.rpow_natCast, mul_zero] using
      (power_log (r := 2) (by norm_num) (6:ℕ)).const_mul 2
  have hL := log_tends.eventually (eventually_ge_atTop 1)
  refine squeeze_zero' ?_ ?_ hlim
  · exact hL.mono fun a hl => by unfold RareCriticalInnovation.ρ; change 0≤(block a:ℝ)*(a^2*ℓ a); positivity
  · filter_upwards [hL] with a hl
    change (block a:ℝ)*(a^2*ℓ a)≤_
    calc
      _ ≤ (2*(ℓ a)^5)*(a^2*ℓ a) := mul_le_mul_of_nonneg_right (block_bounds hl).2 (by positivity)
      _ = _ := by ring

theorem heavy_block_exposure_zero {k : ℝ} (hk : 1≤k) :
    Tendsto (fun a => (block a:ℝ)*a^k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hp : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 0<a := self_mem_nhdsWithin
  refine squeeze_zero' ?_ ?_ terminal
  · exact hp.mono
      (fun a ha => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (show 0≤a from le_of_lt ha) _))
  · filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with a ha hlt
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ha hlt.le hk) (Nat.cast_nonneg _)

-- Only the original root hypotheses enter this projected comparison. Neither a
-- strip-error assumption nor a free choice of auxiliary coin law remains.
set_option maxHeartbeats 700000 in
theorem original_root_stationary_projection {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) (n : ℝ → ℕ) (h : ℝ → ℝ) {q H k τ : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0≤H) (hk1 : 1<k) (hk2 : k≤2)
    (hne : ¬ (fun w => multiplier q r 0 w) =ᵐ[Measure.infinitePi (fun _ : ℕ => μ)] fun _ => (1:ℝ))
    (hkI : Integrable (fun w => (multiplier q r 0 w)^k) (Measure.infinitePi (fun _ : ℕ => μ)))
    (hroot : (∫ w, (multiplier q r 0 w)^k ∂Measure.infinitePi (fun _ : ℕ => μ))=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ),
      0 < multiplier q r 0 w → Real.log (multiplier q r 0 w) ∈ AddSubgroup.zmultiples b))
    (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a∈Icc 0 H)
    (hT : Tendsto (fun a => (n a:ℝ)*(if k=2 then RareCriticalInnovation.ρ a else a^k))
      (𝓝[>] (0:ℝ)) (𝓝 τ)) :
    uniformStationaryProjection μ ν r q n h := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let S := (1+k)/2
  let p := ENNReal.ofReal S
  let ρ (a : ℝ) := if k=2 then RareCriticalInnovation.ρ a else a^k
  have hS1 : 1<S := by dsimp [S]; linarith
  have hSk : S<k := by dsimp [S]; linarith
  have hS2 : S≤2 := by linarith
  have pe : p.toReal=S := ENNReal.toReal_ofReal (zero_le_one.trans hS1.le)
  have hp : 1≤p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hS1.le
  have mf : Measurable (fun y : Y => (q*r y)^k) :=
    (Real.continuous_rpow_const (by linarith : 0≤k)).measurable.comp (mr.const_mul q)
  let w0 (w : ℕ → Y) := w 0
  have m0 : Measurable w0 := measurable_pi_apply 0
  have MP : MeasurePreserving w0 P μ := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0
  have hne' : ¬ (fun y => q*r y) =ᵐ[μ] fun _ => (1:ℝ) := by
    intro H
    exact hne (MP.quasiMeasurePreserving.ae H)
  have hki' : Integrable (fun y => (q*r y)^k) μ := (MP.integrable_comp mf.aestronglyMeasurable).1 hkI
  have hk1' : (∫ y, (q*r y)^k ∂μ)=1 := by
    rw [← MP.map_eq,integral_map (f := fun y => (q*r y)^k) m0.aemeasurable mf.aestronglyMeasurable]
    exact hroot
  obtain ⟨R,hR,hqR,hRN⟩ := observable_subroot_lp μ r mr hr hq (zero_lt_one.trans hS1) hSk hne' hki' hk1'
  obtain ⟨K,hK,hcost⟩ := original_root_strip_envelope μ r mr hr ir h1 hq hq1 hH hk1 hk2
    hne hkI hroot hna h hE
  have hρ : ∀ᶠ a in 𝓝[>] (0:ℝ), a^2≤ρ a := by
    by_cases he : k=2
    · simpa [ρ,he,RareCriticalInnovation.ρ,ℓ] using critical_exposure_lower
    · simpa [ρ,he] using heavy_exposure_lower hk2
  have hρB : Tendsto (fun a => (RareBlockBudgets.block a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    by_cases he : k=2
    · simpa [ρ,he] using critical_block_exposure_zero
    · simpa [ρ,he] using heavy_block_exposure_zero hk1.le
  apply raw_stationary_projection_limit μ ν r mr hr ir h1 y₀ n h ρ hq hq1 hH hT hρ hE
  exact canonical_raw_to_affine_uniform μ ν r mr ir hr h1 hν y₀ n h ρ hq hq1 hH hR hqR hK
    hp ENNReal.ofReal_ne_top (pe ▸ hS1) (pe ▸ hS2) hRN hT hρ hE hρB hcost
end RarePhysicalFamilyApprox
