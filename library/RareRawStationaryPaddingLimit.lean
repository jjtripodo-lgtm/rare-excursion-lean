module

public import RareScheduledPaddingContraction

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace RarePhysicalFamilyApprox
open RareRawRN RareRawPathLaw RareWordCoordinates RareBlockBudgets

def uniformStationaryPadding {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (q : ℝ)
    (n : ℝ → ℕ) (h : ℝ → ℝ) : Prop :=
  let B := block
  let D := strip (2/(-Real.log q))
  ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ hb : 0<B a,
      ∀ S : Set (ScheduleG (n a) (B a) (D a) → ℕ → Y), MeasurableSet S →
      |(scheduledPaddingKernel μ (n a) (B a) (D a) hb ∘ₘ
          ((observedWord (transition (h a*a) q) μ ν (stationary (h a*a) q) (n a)).map
            (wordEquiv (n a)))).real S -
        (stationaryInteriorLaw μ r (h a*a) q (n a) (B a) (D a) hb).real S| ≤ E a

set_option maxHeartbeats 700000 in
theorem raw_stationary_padding_limit {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r : Y → ℝ)
    (mr : Measurable r) (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    (y₀ : Y) (n : ℝ → ℕ) (h ρ : ℝ → ℝ) {q H τ : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0≤H)
    (hT : Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (hρ : ∀ᶠ a in 𝓝[>] (0:ℝ), a^2≤ρ a) (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a∈Icc 0 H)
    (haf : uniformAffine μ ν r q y₀ n h) :
    uniformStationaryPadding μ ν r q n h := by
  let B := block
  let D := strip (2/(-Real.log q))
  let u (a : ℝ) := h a*a
  obtain ⟨E,hE0,hEv⟩ := haf
  let F (a : ℝ) := 4*((n a:ℝ)*u a*q^(D a)) + 8*((B a:ℝ)*u a)
  have J := actual_schedule hq hq1 hH (p := 2) (by norm_num) n h ρ hT hρ hE
  have hF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H := (J.2.1.const_mul 4).add (J.1.const_mul 8)
    simpa [F,u,B,D,mul_assoc,mul_left_comm,mul_comm] using H
  have hS : Tendsto (fun a => 2*Real.sqrt (F a)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero,mul_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hF).const_mul 2
  refine ⟨fun a => E a+2*Real.sqrt (F a),by simpa only [add_zero] using hE0.add hS,?_⟩
  filter_upwards [hEv,RareInteriorSchedule.geometry hq hq1,hE,self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
    log_tends.eventually (eventually_ge_atTop 1),
    J.1.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with a hev hg he ha hl hsmall
  obtain ⟨hb,hev⟩ := hev
  let d := D a-1
  have hDpos : 0<D a := by
    unfold D strip
    exact Nat.ceil_pos.mpr (mul_pos (div_pos (by norm_num) (by linarith [Real.log_neg hq hq1]))
      (zero_lt_one.trans_le hl))
  have hde : d+1=D a := by dsimp [d]; omega
  have hDB : 2*(d+1)≤B a := hde ▸ hg.2
  have hua : 0≤u a := mul_nonneg he.1 ha.le
  have ha1 : u a≤1 := by
    have hb1 : 1≤(B a:ℝ) := by exact_mod_cast hb
    have hh := (le_mul_of_one_le_right hua hb1).trans hsmall.le
    linarith
  have hs : (B a:ℝ)*u a≤1/2 := by simpa [u,mul_comm] using hsmall.le
  let Praw := (observedWord (transition (u a) q) μ ν (stationary (u a) q) (n a)).map
    (wordEquiv (n a))
  let Paff := interiorAffineLaw μ r (u a) q (n a) (B a) d hb y₀
  have : IsProbabilityMeasure (observedWord (transition (u a) q) μ ν (stationary (u a) q) (n a)) :=
    geometric_hmm_probability (u a) q μ ν hua ha1 hq.le hq1 (n a)
  have : IsProbabilityMeasure Praw := (Measure.isProbabilityMeasure_map_iff
    (wordEquiv (n a)).measurable.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure Paff := affine_interior_probability μ r ir hr h1 hua hq.le hq1.le
    (n a) (B a) d hb hDB hs y₀
  refine ⟨hb,fun S mS => ?_⟩
  have H := stationary_padding_event μ r mr hr ir h1 hua hq hq1 (n a) (B a) d hb hDB hs y₀
  have HH : ((2*(n a/B a+2):ℕ):ℝ) * (2*(B a:ℝ)*u a*q^(d+1)) ≤ F a := by
    have he₁ : ((n a/B a:ℕ):ℝ)*(B a:ℝ)≤(n a:ℝ) := by exact_mod_cast Nat.div_mul_le_self (n a) (B a)
    have he₂ : q^(D a)≤1 := pow_le_one₀ hq.le hq1.le
    have ea := mul_le_mul_of_nonneg_right he₁ (mul_nonneg hua (pow_nonneg hq.le (D a)))
    have eb := mul_le_mul_of_nonneg_left he₂ (mul_nonneg (Nat.cast_nonneg (B a)) hua)
    rw [hde]
    unfold F
    push_cast
    nlinarith only [ea,eb]
  have ev (A : Set (Fin (n a) → Y)) (mA : MeasurableSet A) : |Praw.real A - Paff.real A|≤E a :=
    hev A mA
  have E1 := scheduled_padding_contract μ Praw Paff (B a) (D a) hb (E a) ev S mS
  have he2 (S' : Set (ScheduleG (n a) (B a) (D a) → ℕ → Y)) (mS' : MeasurableSet S') :
      |(scheduledPaddingKernel μ (n a) (B a) (D a) hb ∘ₘ Paff).real S' -
      (stationaryInteriorLaw μ r (u a) q (n a) (B a) (D a) hb).real S'|≤2*Real.sqrt (F a) := by
    have h := fun S'' mS'' => (H S'' mS'').trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt HH) (by norm_num))
    rw [hde] at h
    exact h S' mS'
  change |(scheduledPaddingKernel μ (n a) (B a) (D a) hb ∘ₘ Praw).real S -
    (stationaryInteriorLaw μ r (u a) q (n a) (B a) (D a) hb).real S| ≤ _
  exact (abs_sub_le _ _ _).trans (add_le_add E1 (he2 S mS))
end RarePhysicalFamilyApprox
