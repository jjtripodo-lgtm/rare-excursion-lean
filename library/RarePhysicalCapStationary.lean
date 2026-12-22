module

public import RareCappedStationaryError
public import RarePhysicalGroupError
public import RareBlockBudgets

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
namespace RareGroupLikelihood
open RareGroupEnvelope RareActualCappedVisit RareRawStationaryBlock
variable {Y : Type*} [MeasurableSpace Y]

/-- The capped physical single-start score can be replaced by the original
unlabelled IID stationary score on its independent null continuation space.
The cost is uniform over all permitted interior start sets. -/
theorem physical_cap_stationary_L1
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (mr : Measurable r)
    (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    {q : ℝ} (hq : 0<q) (hq1 : q<1) (d : ℕ) (G : Finset ℕ) {a : ℝ} (ha : 0≤a) :
    let muInf := Measure.infinitePi (fun _ : ℕ => μ)
    let p := canonicalWeight q d
    let len := fun l : Fin (d+1) => (l:ℕ)+1
    let c := (1-q)/q
    (∫ w : ℕ → Y, |(1+∑ i ∈ G, a*(Z c i (fun j => q*r (w j))-1)) -
      (1+∑ i ∈ G, a*(single p len r i w-1))| ∂muInf) ≤
      2*(G.card:ℝ)*a*q^(d+1) := by
  let muInf := Measure.infinitePi (fun _ : ℕ => μ)
  let A (j : ℕ) (w : ℕ → Y) := q*r (w j)
  have hm (j : ℕ) : Measurable (A j) := (mr.comp (measurable_pi_apply j)).const_mul _
  have hI : iIndepFun A muInf :=
    iIndepFun_infinitePi (X := fun _ => fun y => q*r y)
      (fun _ => mr.const_mul q)
  have hn (j : ℕ) (w : ℕ → Y) : 0≤A j w := mul_nonneg hq.le (hr (w j))
  have hM (j : ℕ) : (∫⁻ w, ENNReal.ofReal (A j w) ∂muInf) = ENNReal.ofReal q := by
    have mm : Measurable (fun y : Y => ENNReal.ofReal (q*r y)) := (mr.const_mul q).ennreal_ofReal
    have me : Measurable (fun w : ℕ → Y => w j) := measurable_pi_apply j
    have hp := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j
    have hmap : Measure.map (fun w : ℕ → Y => w j) muInf = μ := hp.map_eq
    calc
      _ = ∫⁻ y, ENNReal.ofReal (q*r y) ∂Measure.map (fun w : ℕ → Y => w j) muInf :=
        (lintegral_map mm me).symm
      _ = ENNReal.ofReal q := by
        rw [hmap, ← ofReal_integral_eq_lintegral_ofReal (ir.const_mul q)
          (ae_of_all _ fun y => mul_nonneg hq.le (hr y)), integral_const_mul,h1,mul_one]
  have e (i : ℕ) (w : ℕ → Y) :
      cap A ((1-q)/q) (d+1) i w =
        single (canonicalWeight q d) (fun (l : Fin (d+1)) => (l:ℕ)+1) r i w :=
    (canonical_single r q hq.ne' d i w).symm
  have H := cap_group_stationary_L1 muInf A hm hI hn q hq hq1 hM (d+1) G ha
  simpa only [A,e] using H

/-- The total cap replacement budget goes to zero at the manuscript exposure scale. -/
theorem physical_cap_stationary_budget {q H : ℝ} (hq : 0<q) (hq1 : q<1) (hH : 0≤H)
    (n : ℝ → ℕ) (ρ h : ℝ → ℝ) {τ : ℝ}
    (hT : Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (hρ : ∀ᶠ a in 𝓝[>] (0:ℝ), a^2 ≤ ρ a)
    (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a ∈ Icc 0 H) :
    Tendsto (fun a => 2*(n a:ℝ)*h a*a*q^(RareBlockBudgets.strip (2/(-Real.log q)) a))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have H := RareBlockBudgets.actual_schedule hq hq1 hH (p := 2) (by norm_num) n h ρ hT hρ hE
  simpa only [mul_assoc,mul_zero] using H.2.1.const_mul 2

end RareGroupLikelihood
