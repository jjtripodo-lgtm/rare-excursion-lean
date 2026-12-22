module

public import RareRiskWordCoordinates

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareRawExtremeRisk RareExtremeRisk RareRandomizedRiskTransfer RareRawRN RareRawPathLaw

theorem floor_exposure {ι : Type*} {l : Filter ι}
    (ρ : ι → ℝ) (hp : ∀ᶠ a in l, 0<ρ a) (h0 : Tendsto ρ l (𝓝 0))
    {T : ℝ} (hT : 0≤T) :
    Tendsto (fun a => (⌊T/ρ a⌋₊:ℝ)*ρ a) l (𝓝 T) := by
  have hg : ∀ᶠ a in l, T - ρ a ≤ (⌊T/ρ a⌋₊:ℝ)*ρ a ∧ (⌊T/ρ a⌋₊:ℝ)*ρ a ≤ T := by
    filter_upwards [hp] with a ha
    have ha' : 0 ≤ T/ρ a := div_nonneg hT ha.le
    have hu := (Nat.lt_floor_add_one (T/ρ a))
    have hu' := (div_lt_iff₀ ha).1 hu
    exact ⟨by rw [add_mul,one_mul] at hu'; linarith,
      (le_div_iff₀ ha).1 (Nat.floor_le ha')⟩
  have hlow : Tendsto (fun a => T-ρ a) l (𝓝 T) := by simpa using tendsto_const_nhds.sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (hg.mono fun a ha => ha.1) (hg.mono fun a ha => ha.2)

theorem original_extreme_to_fixed {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q b c : ℝ} (hq : 0≤q) (hq1 : q<1) (hb : 0<b) (hbc : b≤c)
    (ρ : ℝ → ℝ) (ρp : ∀ᶠ a in 𝓝[>] (0:ℝ), 0<ρ a)
    (n : ℝ → ℕ)
    (r : ℝ → ℝ)
    (hfixed : ∀ T > 0,
      Tendsto (fun a => value (Measure.pi (fun _ : Fin (⌊T/ρ a⌋₊) => μ))
        (fun t : Icc b c => originalObservationLaw μ ν q a ⌊T/ρ a⌋₊ t))
        (𝓝[>] (0:ℝ)) (𝓝 (r T))) :
    let R := fun a m => value (Measure.pi (fun _ : Fin m => μ))
      (fun t : Icc b c => originalObservationLaw μ ν q a m t)
    ((Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 0)) →
      Tendsto r (𝓝[>] (0:ℝ)) (𝓝 1) →
      Tendsto (fun a => R a (n a)) (𝓝[>] (0:ℝ)) (𝓝 1)) ∧
    ((Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) atTop) →
      Tendsto r atTop (𝓝 0) →
      Tendsto (fun a => R a (n a)) (𝓝[>] (0:ℝ)) (𝓝 0)) := by
  dsimp only
  let Θ := Icc b c
  let : Nonempty Θ := ⟨⟨b,le_rfl,hbc⟩⟩
  let k (a : ℝ) (t : Θ) := min 1 (max 0 ((t:ℝ)*a))
  let p (a : ℝ) (t : Θ) := transition (k a t) q
  let w (a : ℝ) (t : Θ) := stationary (k a t) q
  have k0 (a : ℝ) (t : Θ) : 0≤k a t := le_min zero_le_one (le_max_left _ _)
  have k1 (a : ℝ) (t : Θ) : k a t≤1 := min_le_left _ _
  have hp (a : ℝ) (t : Θ) (s : Bool) :
      p a t s false + p a t s true = 1 :=
    transition_normalized (k a t) q (k0 a t) (k1 a t) hq hq1.le s
  have hw (a : ℝ) (t : Θ) : w a t false + w a t true = 1 :=
    stationary_normalized (k a t) q (k0 a t) hq1
  let S (a : ℝ) (m : ℕ) := value (nullWord μ m)
    (fun t : Θ => observedWord (p a t) μ ν (w a t) m)
  let R (a : ℝ) (m : ℕ) := value (Measure.pi (fun _ : Fin m => μ))
    (fun t : Θ => originalObservationLaw μ ν q a m t)
  have hlim : Tendsto (fun a : ℝ => c*a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h.const_mul c
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ m, S a m = R a m := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      hlim.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with a haa hac
    intro m
    have hv (t : Θ) : 0≤(t:ℝ)*a ∧ (t:ℝ)*a≤1 := ⟨mul_nonneg
      (hb.le.trans t.property.1) haa.le, ((mul_le_mul_of_nonneg_right t.property.2 haa.le).trans hac.le)⟩
    have hk (t : Θ) : k a t = (t:ℝ)*a := by
      dsimp [k]
      rw [max_eq_right (hv t).1,min_eq_right (hv t).2]
    have e := original_prefix_risk_coordinate μ ν q a m (fun t : Θ => (t:ℝ)) hq hq1 hv
    simpa only [S,p,w,hk] using e
  have hS : ∀ T > 0, Tendsto (fun a => S a ⌊T/ρ a⌋₊) (𝓝[>] (0:ℝ)) (𝓝 (r T)) := by
    intro T hT
    have e := hfixed T hT
    exact e.congr' (he.mono (fun a ha => (ha _).symm))
  obtain ⟨h₀,hInf⟩ := raw_extreme_limits μ ν p w hp hw ρ n r ρp hS
  exact ⟨fun hn hr => (h₀ hn hr).congr' (he.mono fun a ha => ha _),
    fun hn hr => (hInf hn hr).congr' (he.mono fun a ha => ha _)⟩

end RarePhysicalFamilyApprox
