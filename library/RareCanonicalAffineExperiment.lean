module

public import RareCanonicalStrip

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace RarePhysicalFamilyApprox
open RareBlockBudgets RareRawRN RareRawPathLaw RareWordCoordinates RareHellingerProduct
open RareStationaryStripBounds RareRawStationaryBlock

def uniformAffine {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) (r : Y → ℝ) (q : ℝ) (y₀ : Y) (n : ℝ → ℕ) (h : ℝ → ℝ) : Prop :=
  ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ hb : 0<RareBlockBudgets.block a,
      ∀ S : Set (Fin (n a) → Y), MeasurableSet S →
        |((observedWord (transition (h a*a) q) μ ν (stationary (h a*a) q) (n a)).map
            (wordEquiv (n a))).real S -
          (interiorAffineLaw μ r (h a*a) q (n a) (RareBlockBudgets.block a)
            (strip (2/(-Real.log q)) a-1) hb y₀).real S| ≤ E a

theorem canonical_raw_to_affine_uniform {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) (n : ℝ → ℕ) (h ρ : ℝ → ℝ) {q H R K τ : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0≤H) (hR : 0≤R) (hqr : q*R<1) (hK : 0≤K)
    {p : ℝ≥0∞} (hp : 1≤p) (hpf : p≠∞) (hp1 : 1<p.toReal) (hp2 : p.toReal≤2)
    (hrn : eLpNorm r p μ ≤ ENNReal.ofReal R)
    (hT : Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (hρ : ∀ᶠ a in 𝓝[>] (0:ℝ), a^2≤ρ a) (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a∈Icc 0 H)
    (hρB : Tendsto (fun a => (RareBlockBudgets.block a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hcost : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ s : ℕ, s≤strip (2/(-Real.log q)) a → ∀ i : ℕ,
      cost (Measure.infinitePi (fun _ : ℕ => μ))
        (fun w => 1+((s:ℝ)*(h a*a))*(Z ((1-q)/q) i (fun j => q*r (w j))-1)) (fun _ => 1)
        ≤ K*(strip (2/(-Real.log q)) a:ℝ)^2*ρ a) :
    uniformAffine μ ν r q y₀ n h := by
  let u (a : ℝ) := max 0 (min 1 (h a*a))
  let Q (a : ℝ) := RareCanonicalGrouped.coinProduct (u a) q
  have u0 (a : ℝ) : 0≤u a := le_max_left ..
  have u1 (a : ℝ) : u a≤1 := max_le (by norm_num) (min_le_left ..)
  let hcoins (a : ℝ) (k : RareCanonicalGrouped.Key) :
      IsProbabilityMeasure (RareCanonicalGrouped.coinLaw (u a) q k) :=
    RareCanonicalGrouped.coinLaw_probability (u0 a) (u1 a) hq.le hq1.le k
  let hQ (a : ℝ) : IsProbabilityMeasure (Q a) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (RareCanonicalGrouped.coinLaw (u a) q)))
  have mc (k : RareCanonicalGrouped.Key) : Measurable (RareCanonicalGrouped.evalCoin k) :=
    measurable_pi_apply k
  have hi (a : ℝ) : iIndepFun RareCanonicalGrouped.evalCoin (Q a) :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have ht : Tendsto (fun a => (h a*a)*(RareBlockBudgets.block a:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    (actual_schedule hq hq1 hH hp1 n h ρ hT hρ hE).1
  have hm : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ k z,
      Q a (RareCanonicalGrouped.evalCoin k ⁻¹' {z}) = transition (h a*a) q k.2.1 z := by
    filter_upwards [ht.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),hE,
      self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      RareHeavyActualDeletion.manuscript_depth_diverges.eventually (eventually_gt_atTop 0)]
      with a hb he ha hbpos k z
    have ha0 : 0≤h a*a := mul_nonneg he.1 ha.le
    have hB : 1≤(RareBlockBudgets.block a:ℝ) := by exact_mod_cast hbpos
    have ha1 : h a*a≤1 := (le_mul_of_one_le_right ha0 hB).trans hb.le
    have eu : u a=h a*a := by simp [u,min_eq_right ha1,max_eq_right ha0]
    have hmap : (Q a).map (RareCanonicalGrouped.evalCoin k) = RareCanonicalGrouped.coinLaw (u a) q k :=
      Measure.infinitePi_map_eval _ _
    rw [← Measure.map_apply (mc k) (measurableSet_singleton z),hmap,
      RareCanonicalGrouped.coinLaw_singleton,eu]
  exact raw_to_affine_uniform μ ν Q r mr ir hr h1 hν y₀ n h ρ hq hq1 hH hR hqr hK
    hp hpf hp1 hp2 hrn (fun _ => RareCanonicalGrouped.evalCoin) (fun _ => mc) hi hm hT hρ hE hρB hcost
end RarePhysicalFamilyApprox
