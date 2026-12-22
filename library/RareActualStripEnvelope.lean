module

public import RareStationaryVisitTail
public import RareRawFiniteAffineLimit
public import RareCriticalInnovation

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace RareStationaryStripBounds
open RareBlockBudgets RareHellingerProduct RareStripExposureScale
variable {Ω : Type*} [MeasurableSpace Ω]

theorem eventual_strip_parameter {q H : ℝ} (hq : 0<q) (hq1 : q<1) (_hH : 0≤H)
    (h : ℝ → ℝ) (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a∈Icc 0 H) :
    let D := strip (2/(-Real.log q))
    ∀ᶠ a in 𝓝[>] (0:ℝ), (0<a ∧ a≤1 ∧ 1≤ℓ a ∧ 1≤D a) ∧
      ∀ s : ℕ, s≤D a → 0≤(s:ℝ)*h a ∧ (s:ℝ)*h a≤(1+H)*D a ∧ (s:ℝ)*h a*a≤1/2 := by
  let D := strip (2/(-Real.log q))
  have he := (terminal.const_mul H).eventually (Iio_mem_nhds
    (show H*(0:ℝ)<1/2 by norm_num))
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))),
    log_tends.eventually (eventually_ge_atTop 1),hE,he,RareInteriorSchedule.geometry hq hq1]
    with a ha hlt hl hha he hg
  have hp : 0<D a := by
    unfold D strip
    exact Nat.ceil_pos.mpr (mul_pos (div_pos (by norm_num) (by linarith [Real.log_neg hq hq1]))
      (zero_lt_one.trans_le hl))
  refine ⟨⟨ha,hlt.le,hl,hp⟩,fun s hs => ⟨mul_nonneg (Nat.cast_nonneg _) hha.1,?_,?_⟩⟩
  · calc
      _ ≤ (D a:ℝ)*H := mul_le_mul (by exact_mod_cast hs) hha.2 hha.1 (Nat.cast_nonneg _)
      _ ≤ _ := by dsimp [D]; nlinarith only [Nat.cast_nonneg (α := ℝ) (strip (2/(-Real.log q)) a)]
  · have hD : D a≤block a := by dsimp [D]; omega
    have hsd : (s:ℝ)≤(block a:ℝ) := by exact_mod_cast hs.trans hD
    have ee := mul_le_mul_of_nonneg_right
      (mul_le_mul hsd hha.2 hha.1 (Nat.cast_nonneg _)) ha.le
    exact ee.trans (by simpa only [mul_assoc,mul_comm,mul_left_comm] using he.le)

theorem heavy_strip_envelope (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ)
    (mZ : ∀ i, Measurable (Z i)) (hn : ∀ i, ∀ᵐ w ∂μ, 0≤Z i w) {q H K k : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0≤H) (hK : 0≤K) (hk1 : 1<k) (hk2 : k<2)
    (hTail : ∀ i x, 0<x → μ {w | x<Z i w} ≤ ENNReal.ofReal (K*x^(-k)))
    (h : ℝ → ℝ) (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a∈Icc 0 H) :
    let D := strip (2/(-Real.log q))
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ s : ℕ, s≤D a → ∀ i : ℕ,
      cost μ (fun w => 1+((s:ℝ)*(h a*a))*(Z i w-1)) (fun _ => 1) ≤ C*(D a:ℝ)^2*a^k := by
  let D := strip (2/(-Real.log q))
  let C := 4*(1+H)^2*(1+K*2/(2-k)+K*(1+1/(k-1)))
  have e₂ : 0<2-k := by linarith
  have e₁ : 0<k-1 := by linarith
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [eventual_strip_parameter hq hq1 hH h hE] with a ha s hs i
  obtain ⟨ha0,ha1,hl,hD⟩ := ha.1
  obtain ⟨h0,hb,hsmall⟩ := ha.2 s hs
  rw [← mul_assoc (s:ℝ) (h a) a]
  exact heavy_width_bound μ (Z i) (mZ i) (hn i) ha0 ha1 hK hk1 hk2
    (by linarith) (by exact_mod_cast hD) h0 hb hsmall (hTail i)

theorem critical_strip_envelope (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ)
    (mZ : ∀ i, Measurable (Z i)) (hn : ∀ i, ∀ᵐ w ∂μ, 0≤Z i w) {q H K : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0≤H) (hK : 0≤K)
    (hTail : ∀ i x, 0<x → μ {w | x<Z i w} ≤ ENNReal.ofReal (K*x^(-(2:ℝ))))
    (h : ℝ → ℝ) (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a∈Icc 0 H) :
    let D := strip (2/(-Real.log q))
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ s : ℕ, s≤D a → ∀ i : ℕ,
      cost μ (fun w => 1+((s:ℝ)*(h a*a))*(Z i w-1)) (fun _ => 1) ≤
        C*(D a:ℝ)^2*RareCriticalInnovation.ρ a := by
  let D := strip (2/(-Real.log q))
  let C := 4*(1+H)^2*(2+6*K)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [eventual_strip_parameter hq hq1 hH h hE] with a ha s hs i
  obtain ⟨ha0,ha1,hl,hD⟩ := ha.1
  obtain ⟨h0,hb,hsmall⟩ := ha.2 s hs
  rw [← mul_assoc (s:ℝ) (h a) a]
  exact critical_width_bound μ (Z i) (mZ i) (hn i) ha0 hl hK
    (by linarith) (by exact_mod_cast hD) h0 hb hsmall (hTail i)

theorem regular_strip_envelope (μ : Measure Ω) (Z : ℕ → Ω → ℝ)
    (mZ : ∀ i, Measurable (Z i)) (hn : ∀ i, ∀ᵐ w ∂μ, 0≤Z i w) {q H K : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0≤H) (hK : 0≤K)
    (hi : ∀ i, Integrable (fun w => (Z i w-1)^2) μ)
    (hV : ∀ i, (∫ w, (Z i w-1)^2 ∂μ)≤K)
    (h : ℝ → ℝ) (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a∈Icc 0 H) :
    let D := strip (2/(-Real.log q))
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ s : ℕ, s≤D a → ∀ i : ℕ,
      cost μ (fun w => 1+((s:ℝ)*(h a*a))*(Z i w-1)) (fun _ => 1) ≤ C*(D a:ℝ)^2*a^2 := by
  let D := strip (2/(-Real.log q))
  let C := 2*K*(1+H)^2
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [eventual_strip_parameter hq hq1 hH h hE] with a ha s hs i
  obtain ⟨ha0,ha1,hl,hD⟩ := ha.1
  obtain ⟨h0,hb,hsmall⟩ := ha.2 s hs
  rw [← mul_assoc (s:ℝ) (h a) a]
  have hm := regular_scaled (a := a) (by positivity : 0≤(D a:ℝ)) (show 0≤1+H by positivity) h0 hb
  have hh := regular_single_bound μ (Z i) (mZ i) (hn i) (hi i) (mul_nonneg h0 ha0.le)
    (hsmall.trans (by norm_num))
  refine hh.trans ?_
  have hV' := mul_le_mul_of_nonneg_left (hV i) (show 0≤2*((s:ℝ)*h a*a)^2 by positivity)
  have hm' := mul_le_mul_of_nonneg_left hm (show 0≤2*K by positivity)
  calc
    _ ≤ 2*((s:ℝ)*h a*a)^2*K := hV'
    _ = (2*K)*((s:ℝ)*h a*a)^2 := by ring
    _ ≤ _ := by convert hm' using 1; dsimp [C,D]; ring
end RareStationaryStripBounds
