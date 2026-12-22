module

public import RareScheduledStationaryProjection
public import RareCanonicalAffineExperiment
public import RareScheduledAnalyticBudgets

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace RarePhysicalFamilyApprox
open RareRawRN RareRawPathLaw RareWordCoordinates RareBlockBudgets

def uniformStationaryProjection {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (q : ℝ)
    (n : ℝ → ℕ) (h : ℝ → ℝ) : Prop :=
  ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ hb : 0<block a,
      ∀ S : Set (Fin (n a) → Y), MeasurableSet S →
      |((observedWord (transition (h a*a) q) μ ν (stationary (h a*a) q) (n a)).map
            (wordEquiv (n a))).real S -
        ((stationaryInteriorLaw μ r (h a*a) q (n a) (block a) (strip (2/(-Real.log q)) a) hb).map
         (stationaryInteriorReadout (n a) (block a) (strip (2/(-Real.log q)) a) hb)).real S| ≤ E a

theorem raw_stationary_projection_limit {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ)
    (mr : Measurable r) (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    (y₀ : Y) (n : ℝ → ℕ) (h ρ : ℝ → ℝ) {q H τ : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0≤H)
    (hT : Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (hρ : ∀ᶠ a in 𝓝[>] (0:ℝ), a^2≤ρ a) (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a∈Icc 0 H)
    (haf : uniformAffine μ ν r q y₀ n h) :
    uniformStationaryProjection μ ν r q n h := by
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
  refine ⟨hb,fun S mS => ?_⟩
  have H := stationary_projection_event μ r mr hr ir h1 hua hq hq1 (n a) (B a) d hb hDB
    (by simpa [u,mul_comm] using hsmall.le) y₀ S mS
  have HH : ((2*(n a/B a+2):ℕ):ℝ) * (2*(B a:ℝ)*u a*q^(d+1)) ≤ F a := by
    have he₁ : ((n a/B a:ℕ):ℝ)*(B a:ℝ)≤(n a:ℝ) := by exact_mod_cast Nat.div_mul_le_self (n a) (B a)
    have he₂ : q^(D a)≤1 := pow_le_one₀ hq.le hq1.le
    have ea := mul_le_mul_of_nonneg_right he₁ (mul_nonneg hua (pow_nonneg hq.le (D a)))
    have eb := mul_le_mul_of_nonneg_left he₂ (mul_nonneg (Nat.cast_nonneg (B a)) hua)
    rw [hde]
    unfold F
    push_cast
    nlinarith only [ea,eb]
  have ee := H.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt HH) (by norm_num))
  rw [hde] at ee
  exact (abs_sub_le _ _ _).trans (add_le_add (hev S mS) ee)
end RarePhysicalFamilyApprox
