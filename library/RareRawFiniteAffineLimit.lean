module

public import RareScheduledStripCosts
public import RareScheduledAnalyticBudgets

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace RarePhysicalFamilyApprox
open RareGroupLikelihood RareHellingerProduct RareRawPathLaw
  RareRawRN RareWordCoordinates
open RareBlockBudgets

-- Fixed bounded elaboration budget for the guarded dependent finite schedule.
set_option maxHeartbeats 700000 in
theorem raw_to_affine_uniform {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ω : ℝ → Measure Ω) [∀ a, IsProbabilityMeasure (ω a)]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) (n : ℝ → ℕ) (h ρ : ℝ → ℝ) {q H R K τ : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0≤H) (hR : 0≤R) (hqr : q*R<1) (hK : 0≤K)
    {p : ℝ≥0∞} (hp : 1≤p) (hpf : p≠∞) (hp1 : 1<p.toReal) (hp2 : p.toReal≤2)
    (hrn : eLpNorm r p μ ≤ ENNReal.ofReal R)
    (coin : ℝ → Key → Ω → Bool)
    (mc : ∀ a k, Measurable (coin a k)) (hi : ∀ a, iIndepFun (coin a) (ω a))
    (hm : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ k z, (ω a) (coin a k ⁻¹' {z}) = transition (h a*a) q k.2.1 z)
    (hT : Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (hρ : ∀ᶠ a in 𝓝[>] (0:ℝ), a^2≤ρ a) (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a∈Icc 0 H)
    (hρB : Tendsto (fun a => (block a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hcost : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ s : ℕ, s≤strip (2/(-Real.log q)) a → ∀ i : ℕ,
      cost (Measure.infinitePi (fun _ : ℕ => μ))
        (fun w => 1+((s:ℝ)*(h a*a))*(RareRawStationaryBlock.Z ((1-q)/q) i (fun j => q*r (w j))-1)) (fun _ => 1)
        ≤ K*(strip (2/(-Real.log q)) a:ℝ)^2*ρ a) :
    ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ hb : 0<block a,
        ∀ S : Set (Fin (n a) → Y), MeasurableSet S →
          |((observedWord (transition (h a*a) q) μ ν (stationary (h a*a) q) (n a)).map
              (wordEquiv (n a))).real S -
            (interiorAffineLaw μ r (h a*a) q (n a) (block a) (strip (2/(-Real.log q)) a-1)
              hb y₀).real S| ≤ E a := by
  classical
  let B := block
  let D := strip (2/(-Real.log q))
  let u (a : ℝ) := h a*a
  let M (a : ℝ) := n a/B a
  let D₀ := R+((1-q)*R)/(1-q*R)
  let C := 4*(1/2+D₀+2*D₀^2)^p.toReal
  let G (a : ℝ) := C*(((M a:ℝ)+2)*(u a*(B a:ℝ))^(2*p.toReal))
  let W (a : ℝ) := (2*K)*(((M a:ℝ)+2)*(D a:ℝ)^2*ρ a)
  let E (a : ℝ) := u a/(1-q+u a)+(n a:ℝ)*u a*q^(D a) +
    2*(((M a:ℝ)+2)*(D a:ℝ)^2*(u a)^2) + 2*((B a:ℝ)*u a) +
    (2*Real.sqrt (G a)+2*Real.sqrt (W a))+2*Real.sqrt (G a)
  have J := RareInteriorSchedule.scheduled_analytic_budgets hq hq1 hH hp1 n ρ h hT hρ hE hρB
  have hG : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa only [G,mul_zero] using J.2.2.2.2.1.const_mul C
  have hW : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa only [W,mul_zero] using J.2.2.2.2.2.const_mul (2*K)
  have hsg : Tendsto (fun a => 2*Real.sqrt (G a)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero,mul_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hG).const_mul 2
  have hsw : Tendsto (fun a => 2*Real.sqrt (W a)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero,mul_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hW).const_mul 2
  have hlimit := (((((J.1.add J.2.1).add (J.2.2.1.const_mul 2)).add (J.2.2.2.1.const_mul 2)).add
    (hsg.add hsw)).add hsg)
  refine ⟨E, by simpa only [E,add_zero,mul_zero] using hlimit,?_⟩
  have hs₁ : ∀ᶠ a in 𝓝[>] (0:ℝ), (B a:ℝ)*u a < 1/2 :=
    J.2.2.2.1.eventually (Iio_mem_nhds (by norm_num))
  have hs₂ : ∀ᶠ a in 𝓝[>] (0:ℝ), (B a:ℝ)*u a*D₀ < 1/2 := by
    have zz : Tendsto (fun a => (B a:ℝ)*u a*D₀) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [zero_mul] using J.2.2.2.1.mul_const D₀
    exact zz.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hs₁,hs₂,RareInteriorSchedule.geometry hq hq1,
    self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hE,hcost,hm,hρ,
    log_tends.eventually (eventually_ge_atTop 1)] with a hs hsK hg ha he hcost hm hρ hl
  let d := D a-1
  have hDpos : 0<D a := by
    unfold D strip
    have hc : 0<(2:ℝ)/(-Real.log q) := div_pos (by norm_num) (by linarith [Real.log_neg hq hq1])
    exact Nat.ceil_pos.mpr (mul_pos hc (zero_lt_one.trans_le hl))
  have hde : d+1=D a := by dsimp [d]; omega
  have hDB : 2*(d+1)≤B a := hde ▸ hg.2
  have hBN : 1≤(B a:ℝ) := by exact_mod_cast hg.1
  have hua : 0≤u a := mul_nonneg he.1 ha.le
  have hu1 : u a≤1 := by
    have hh := (le_mul_of_one_le_left hua hBN).trans hs.le
    linarith
  have HCost (b : Bool) :
      groupCostSum μ r (u a) q (n a) (B a) d hg.1 b y₀ ≤ G a := by
    have e := groupCostSum_bound μ r mr hr hua hu1 hq hq1 hR hqr hp hpf hp2 hrn
      (n a) (B a) d hg.1 hDB b y₀ (by simpa only [← mul_assoc] using hsK.le) hs.le
    refine e.trans_eq ?_
    unfold G C D₀ M
    push_cast
    rw [mul_comm (u a) (B a:ℝ)]
    ring
  have hda : ((d+1:ℕ):ℝ)*u a≤1 := by
    have hle : ((d+1:ℕ):ℝ)≤(B a:ℝ) := by exact_mod_cast (show d+1≤B a by omega)
    have ee := (mul_le_mul_of_nonneg_right hle hua).trans hs.le
    linarith
  have HStrip : stripAffineCostSum μ r (u a) q (n a) (B a) d hg.1 y₀ ≤ W a := by
    have e := stripAffineCostSum_bound μ r mr hr ir h1 hq hq1 hua
      (mul_nonneg (mul_nonneg hK (sq_nonneg (D a:ℝ))) ((sq_nonneg a).trans hρ)) (n a) (B a) d hg.1 hDB y₀ hda
      (fun s hs i => hcost s (show s≤D a from by rwa [← hde]) i)
    refine e.trans_eq ?_
    unfold W M
    push_cast
    ring
  refine ⟨hg.1,fun S hS => ?_⟩
  have ev := stationary_schedule_affine_event μ ν (ω a) r mr ir hr h1 hν
    (n a) (B a) d hg.1 hDB (coin a) (mc a) (hi a)
    (u a) q hua hu1 hq.le hq1 hm hs.le y₀ S hS
  have hb₁ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (HCost false)) (by norm_num : (0:ℝ)≤2)
  have hb₂ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt HStrip) (by norm_num : (0:ℝ)≤2)
  have hb₃ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (HCost true)) (by norm_num : (0:ℝ)≤2)
  refine ev.trans ?_
  unfold E M
  rw [hde]
  push_cast
  have hcol : (2*((n a/B a:ℕ):ℝ)+2)*(D a:ℝ)^2*(u a)^2 ≤
      2*((((n a/B a:ℕ):ℝ)+2)*(D a:ℝ)^2*(u a)^2) := by
    nlinarith only [mul_nonneg (sq_nonneg (D a:ℝ)) (sq_nonneg (u a))]
  linarith only [hb₁,hb₂,hb₃,hcol]
end RarePhysicalFamilyApprox
