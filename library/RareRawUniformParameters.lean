module

public import RareCanonicalRawPadding

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace RarePhysicalFamilyApprox

/-- Moving-parameter estimates imply eventual uniformity on a fixed nonempty
set. The proof uses a bad parameter at each violating scale. -/
theorem uniform_of_moving {α β : Type*} {l : Filter α} (K : Set β) (b : β)
    (hb : b ∈ K) (R : α → β → Prop)
    (h : ∀ f : α → β, (∀ᶠ a in l, f a ∈ K) → ∀ᶠ a in l, R a (f a)) :
    ∀ᶠ a in l, ∀ t ∈ K, R a t := by
  classical
  let f (a : α) : β := if hf : ∃ t ∈ K, ¬ R a t then hf.choose else b
  have hf (a : α) : f a ∈ K := by
    unfold f
    split
    · rename_i ht
      exact ht.choose_spec.1
    · exact hb
  filter_upwards [h f (Eventually.of_forall hf)] with a ha t ht
  by_contra hn
  have hw : ∃ t ∈ K, ¬ R a t := ⟨t,ht,hn⟩
  exact hw.choose_spec.2 (by simpa only [f,dite_eq_left hw] using ha)

open RareRawRN RareRawPathLaw RareWordCoordinates RareBlockBudgets

def compactStationaryComparison {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (q H : ℝ)
    (n : ℝ → ℕ) (δ : ℝ) : Prop :=
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ hb : 0 < block a,
      ∀ t ∈ Icc 0 H,
        let D := strip (2/(-Real.log q)) a
        let P := (observedWord (transition (t*a) q) μ ν (stationary (t*a) q) (n a)).map
          (wordEquiv (n a))
        let Q := stationaryInteriorLaw μ r (t*a) q (n a) (block a) D hb
        (∀ S : Set (Fin (n a) → Y), MeasurableSet S →
          |P.real S -
            (Q.map (stationaryInteriorReadout (n a) (block a) D hb)).real S| ≤ δ) ∧
        (∀ S : Set (ScheduleG (n a) (block a) D → ℕ → Y), MeasurableSet S →
          |(scheduledPaddingKernel μ (n a) (block a) D hb ∘ₘ P).real S -
            Q.real S| ≤ δ)

theorem joint_uniform_raw_comparison {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (q H : ℝ)
    (n : ℝ → ℕ) (hH : 0 ≤ H)
    (proj : ∀ h : ℝ → ℝ, (∀ᶠ a in 𝓝[>] (0:ℝ), h a ∈ Icc 0 H) →
      uniformStationaryProjection μ ν r q n h)
    (pad : ∀ h : ℝ → ℝ, (∀ᶠ a in 𝓝[>] (0:ℝ), h a ∈ Icc 0 H) →
      uniformStationaryPadding μ ν r q n h)
    {δ : ℝ} (hδ : 0 < δ) :
    compactStationaryComparison μ ν r q H n δ := by
  let R (a t : ℝ) : Prop :=
    ∃ hb : 0 < block a,
      let D := strip (2/(-Real.log q)) a
      let P := (observedWord (transition (t*a) q) μ ν (stationary (t*a) q) (n a)).map
        (wordEquiv (n a))
      let Q := stationaryInteriorLaw μ r (t*a) q (n a) (block a) D hb
      (∀ S : Set (Fin (n a) → Y), MeasurableSet S →
        |P.real S - (Q.map (stationaryInteriorReadout (n a) (block a) D hb)).real S| ≤ δ) ∧
      (∀ S : Set (ScheduleG (n a) (block a) D → ℕ → Y), MeasurableSet S →
        |(scheduledPaddingKernel μ (n a) (block a) D hb ∘ₘ P).real S - Q.real S| ≤ δ)
  have h0 : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl,hH⟩
  have hu : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ t ∈ Icc 0 H, R a t := by
    apply uniform_of_moving _ 0 h0 R
    intro h hh
    obtain ⟨E₁,hE₁,hev₁⟩ := proj h hh
    obtain ⟨E₂,hE₂,hev₂⟩ := pad h hh
    filter_upwards [hev₁,hev₂,hE₁.eventually (Iio_mem_nhds hδ),
      hE₂.eventually (Iio_mem_nhds hδ)] with a ht₁ ht₂ hd₁ hd₂
    obtain ⟨hb,H₁⟩ := ht₁
    obtain ⟨_,H₂⟩ := ht₂
    exact ⟨hb,fun S mS => (H₁ S mS).trans hd₁.le,fun S mS => (H₂ S mS).trans hd₂.le⟩
  unfold compactStationaryComparison
  filter_upwards [hu] with a ha
  obtain ⟨hb,_⟩ := ha 0 h0
  exact ⟨hb,fun t ht => (ha t ht).choose_spec⟩

open RareStationaryStripBounds RareRawStationaryBlock ExcursionPerpetuityAtRoot

-- Bounded budget for assembling the actual raw-law comparison.
set_option maxHeartbeats 550000 in
theorem original_root_compact_block_comparison {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) (n : ℝ → ℕ) {q H k τ : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0≤H) (hk1 : 1<k) (hk2 : k≤2)
    (hne : ¬ (fun w => multiplier q r 0 w) =ᵐ[Measure.infinitePi (fun _ : ℕ => μ)] fun _ => (1:ℝ))
    (hkI : Integrable (fun w => (multiplier q r 0 w)^k) (Measure.infinitePi (fun _ : ℕ => μ)))
    (hroot : (∫ w, (multiplier q r 0 w)^k ∂Measure.infinitePi (fun _ : ℕ => μ))=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ),
      0 < multiplier q r 0 w → Real.log (multiplier q r 0 w) ∈ AddSubgroup.zmultiples b))
    (hT : Tendsto (fun a => (n a:ℝ)*(if k=2 then RareCriticalInnovation.ρ a else a^k))
      (𝓝[>] (0:ℝ)) (𝓝 τ))
    {δ : ℝ} (hδ : 0 < δ) : compactStationaryComparison μ ν r q H n δ := by
  apply joint_uniform_raw_comparison μ ν r q H n hH _ _ hδ
  · intro h hE
    exact original_root_stationary_projection μ ν r mr ir hr h1 hν y₀ n h hq hq1 hH hk1 hk2 hne hkI hroot hna hE hT
  · intro h hE
    exact original_root_stationary_padding μ ν r mr ir hr h1 hν y₀ n h hq hq1 hH hk1 hk2 hne hkI hroot hna hE hT

-- Bounded budget for assembling the actual raw-law comparison.
set_option maxHeartbeats 550000 in
theorem original_regular_compact_block_comparison {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) (n : ℝ → ℕ) {q H τ : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0≤H)
    (hi₂ : Integrable (fun y => (q*r y)^2) μ) (hm₂ : (∫ y, (q*r y)^2 ∂μ)<1)
    (hT : Tendsto (fun a => (n a:ℝ)*a^2) (𝓝[>] (0:ℝ)) (𝓝 τ))
    {δ : ℝ} (hδ : 0 < δ) : compactStationaryComparison μ ν r q H n δ := by
  apply joint_uniform_raw_comparison μ ν r q H n hH _ _ hδ
  · intro h hE
    exact original_regular_stationary_projection μ ν r mr ir hr h1 hν y₀ n h hq hq1 hH hi₂ hm₂ hE hT
  · intro h hE
    exact original_regular_stationary_padding μ ν r mr ir hr h1 hν y₀ n h hq hq1 hH hi₂ hm₂ hE hT

end RarePhysicalFamilyApprox
