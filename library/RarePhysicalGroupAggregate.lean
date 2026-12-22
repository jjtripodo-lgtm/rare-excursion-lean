module

public import RarePhysicalGroupHellinger
public import RareBlockBudgets

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology
namespace RareGroupLikelihood
open RareGroupEnvelope RareActualCappedVisit

noncomputable def physicalGroupCost {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (r : Y → ℝ) (a q : ℝ) (n d : ℕ) (G : Finset ℕ) (y₀ : Y) : ℝ≥0∞ :=
  let p := canonicalWeight q d
  let len := fun l : Fin (d+1) => (l:ℕ)+1
  ∫⁻ y : Fin n → Y, ENNReal.ofReal (RareStripHellinger.sqH
    (∑ S ∈ G.powerset, component p len r a G S (extendWord y₀ n y))
    (1+∑ i ∈ G, a*(single p len r i (extendWord y₀ n y)-1)))
    ∂(Measure.pi (fun _ : Fin n => μ))

/-- For actual capped block densities, the sum of their root-density linearization
errors vanishes on the manuscript block schedule, uniformly along moving bounded h. -/
theorem physical_group_aggregate_error {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (mr : Measurable r)
    (hr : ∀ y, 0≤r y) (y₀ : Y) {q R H : ℝ}
    (hq : 0<q) (hq1 : q<1) (hR : 0≤R) (hqr : q*R<1) (hH : 0≤H)
    {b : ℝ≥0∞} (hb : 1≤b) (hbf : b≠∞) (hb1 : 1<b.toReal) (hb2 : b.toReal≤2)
    (hrn : eLpNorm r b μ ≤ ENNReal.ofReal R)
    (n : ℝ → ℕ) (ρ h : ℝ → ℝ) (d : ℝ → ℕ) (G : ℝ → ℕ → Finset ℕ) {τ : ℝ}
    (hT : Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (hρ : ∀ᶠ a in 𝓝[>] (0:ℝ), a^2 ≤ ρ a)
    (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a ∈ Icc 0 H)
    (hgroups : ∀ a i, G a i ⊆ Finset.range (RareBlockBudgets.block a))
    (hfit : ∀ a i j, j ∈ G a i → j+(d a+1) ≤ RareBlockBudgets.block a) :
    Tendsto (fun a => ∑ i ∈ Finset.range (n a / RareBlockBudgets.block a),
      (physicalGroupCost μ r (h a*a) q (RareBlockBudgets.block a) (d a) (G a i) y₀).toReal)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let B := RareBlockBudgets.block
  let K := R+((1-q)*R)/(1-q*R)
  let U : ℝ := 1/2+K+2*K^2
  let z (a : ℝ) := h a*a*(B a:ℝ)
  let N (a : ℝ) := n a/B a
  have hK : 0≤K := add_nonneg hR (div_nonneg (mul_nonneg (by linarith) hR) (by linarith))
  have hU : 0≤U := by dsimp [U]; positivity
  have budgets := RareBlockBudgets.actual_schedule hq hq1 hH hb1 n h ρ hT hρ hE
  have hz : Tendsto z (𝓝[>] (0:ℝ)) (𝓝 0) := budgets.1
  have hs : Tendsto (fun a : ℝ => (N a:ℝ)*z a^(2*b.toReal))
      (𝓝[>] (0:ℝ)) (𝓝 0) := budgets.2.2.2.1
  have hlim := hs.const_mul (2*U^b.toReal)
  refine squeeze_zero_norm' ?_ (by simpa using hlim)
  have ez : ∀ᶠ a in 𝓝[>] (0:ℝ), z a < 1/2 :=
    hz.eventually (eventually_lt_nhds (by norm_num))
  have ezK : ∀ᶠ a in 𝓝[>] (0:ℝ), z a*K < 1/2 :=
    (by simpa using hz.mul_const K : Tendsto (fun a => z a*K) (𝓝[>] (0:ℝ)) (𝓝 0)).eventually
      (eventually_lt_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hE, ez, ezK] with a ha eh haB haBK
  have haa : 0≤h a*a := mul_nonneg eh.1 (le_of_lt ha)
  have hB : 0≤(B a:ℝ) := Nat.cast_nonneg _
  have hz0 : 0≤z a := mul_nonneg haa hB
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)]
  have hpt (i : ℕ) :
      (physicalGroupCost μ r (h a*a) q (B a) (d a) (G a i) y₀).toReal ≤
        2*U^b.toReal*z a^(2*b.toReal) := by
    by_cases hgi : (G a i).card=0
    · have e : G a i = ∅ := Finset.card_eq_zero.mp hgi
      simp [physicalGroupCost,e,RareGroupEnvelope.component_empty,RareStripHellinger.sqH]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hU _)) (Real.rpow_nonneg hz0 _)
    · have hcard₀ : 1≤((G a i).card:ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hgi)
      have hcard : ((G a i).card:ℝ) ≤ (B a:ℝ) := by
        exact_mod_cast (Finset.card_le_card (hgroups a i)).trans_eq (Finset.card_range _)
      have hal : ((G a i).card:ℝ)*(h a*a) ≤ z a := by
        simpa only [z,mul_comm, mul_left_comm, mul_assoc] using
          mul_le_mul_of_nonneg_right hcard haa
      have haq : h a*a≤1 := by
        have := (le_mul_of_one_le_left haa hcard₀).trans (hal.trans haB.le)
        linarith
      have hkq : ((G a i).card:ℝ)*(h a*a*K) ≤ 1/2 := by
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hal hK).trans haBK.le
      have e := physical_group_hellinger_error μ r mr hr haa haq hq hq1 hR hqr hb hbf hb2 hrn
        (B a) (d a) (G a i) (hgroups a i) (hfit a i) y₀ hkq (hal.trans haB.le)
      let X := U*(((G a i).card:ℝ)*(h a*a))^2
      have hX : 0≤X := by dsimp [X]; positivity
      have hbr : 0≤b.toReal := ENNReal.toReal_nonneg
      have e' : physicalGroupCost μ r (h a*a) q (B a) (d a) (G a i) y₀ ≤ ENNReal.ofReal (2*X^b.toReal) := by
        rw [ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_rpow_of_nonneg hX hbr]
        simpa [X,U,K,physicalGroupCost] using e
      have er := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) e'
      rw [ENNReal.toReal_ofReal (by positivity)] at er
      refine er.trans ?_
      rw [show X^b.toReal = U^b.toReal * (((G a i).card:ℝ)*(h a*a))^(2*b.toReal) by
        unfold X
        rw [Real.mul_rpow hU (sq_nonneg _),← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
        norm_num]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) haa) hal (mul_nonneg (by norm_num) hbr))
        (by positivity)
  calc
    _ ≤ ∑ _i ∈ Finset.range (N a), 2*U^b.toReal*z a^(2*b.toReal) :=
      Finset.sum_le_sum (fun i _ => hpt i)
    _ = (2*U^b.toReal)*((N a:ℝ)*z a^(2*b.toReal)) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring
end RareGroupLikelihood
