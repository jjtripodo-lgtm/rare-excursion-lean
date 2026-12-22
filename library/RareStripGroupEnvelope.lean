module

public import RareActualStripCost
public import RareCappedStationaryError
public import RarePhysicalGroupHellinger

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace RareStripGroupEnvelope
open RareHellingerProduct RareStripHellinger RareActualCappedVisit RareRawStationaryBlock
variable {Ω : Type*} [MeasurableSpace Ω]

theorem affine_group_to_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Finset ℕ) (z : ℕ → Ω → ℝ) (iz : ∀ i, Integrable (z i) μ)
    (hz : ∀ i x, 0≤z i x) {a : ℝ} (ha : 0≤a) (hG : (G.card:ℝ)*a≤1) :
    let v (x : Ω) := 1+∑ i ∈ G, a*(z i x-1)
    let v₁ (i : ℕ) (x : Ω) := 1+((G.card:ℝ)*a)*(z i x-1)
    cost μ v (fun _ => 1) ≤
      (G.card:ℝ)⁻¹ * ∑ i ∈ G, cost μ (v₁ i) (fun _ => 1) := by
  classical
  dsimp only
  by_cases h0 : G = ∅
  · simp [h0,cost,sqH]
  let g : ℝ := G.card
  have hg : 0<g := by unfold g; exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
  let v₁ (i : ℕ) (x : Ω) := 1+(g*a)*(z i x-1)
  have h₁ (i : ℕ) (x : Ω) : 0≤v₁ i x := by
    dsimp [v₁]
    nlinarith only [hG, mul_nonneg (mul_nonneg hg.le ha) (hz i x)]
  have iv (i : ℕ) : Integrable (v₁ i) μ :=
    (integrable_const 1).add (((iz i).sub (integrable_const 1)).const_mul (g*a))
  have hcost (i : ℕ) : Integrable (fun x => sqH (v₁ i x) 1) μ :=
    (cost_affinity μ (v₁ i) (fun _ => 1) (iv i) (integrable_const 1) (h₁ i) (fun _ => zero_le_one)).1
  have hsum : (∑ _i ∈ G, g⁻¹) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hg.ne'
  have he (x : Ω) : (∑ i ∈ G, g⁻¹*v₁ i x) = 1+∑ i ∈ G, a*(z i x-1) := by
    have hf (i : ℕ) : g⁻¹ * v₁ i x = g⁻¹+a*(z i x-1) := by
      unfold v₁
      field_simp
    simp_rw [hf,Finset.sum_add_distrib,hsum]
  let u (x : Ω) := 1+∑ i ∈ G, a*(z i x-1)
  have hu (x : Ω) : 0≤u x := by
    rw [show u x = _ from (he x).symm]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (inv_nonneg.mpr hg.le) (h₁ i x))
  have iu : Integrable u μ := (integrable_const 1).add
    (integrable_finsetSum _ fun i _ => ((iz i).sub (integrable_const 1)).const_mul a)
  have hh := (cost_affinity μ u (fun _ => 1) iu (integrable_const 1) hu (fun _ => zero_le_one)).1
  have hiS : Integrable (fun x => ∑ i ∈ G, g⁻¹*sqH (v₁ i x) 1) μ :=
    integrable_finsetSum _ (fun i _ => (hcost i).const_mul _)
  have h := integral_mono_ae hh hiS (ae_of_all _ fun x => by
    change sqH (u x) 1 ≤ ∑ i ∈ G, g⁻¹*sqH (v₁ i x) 1
    rw [show u x = _ from (he x).symm]
    exact mixture_vs_one G (fun _ => g⁻¹) (fun i => v₁ i x)
      (fun _ => inv_nonneg.mpr hg.le) (fun i => h₁ i x) hsum)
  have hh' : (∫ x, ∑ i ∈ G, g⁻¹ * sqH (v₁ i x) 1 ∂μ) =
      g⁻¹ * ∑ i ∈ G, cost μ (v₁ i) (fun _ => 1) := by
    rw [integral_finsetSum _ (fun i _ => (hcost i).const_mul _),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => integral_const_mul _ _)
  exact h.trans_eq hh'

theorem capped_single_to_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ j, Measurable (A j)) (hi : iIndepFun A μ)
    (hpos : ∀ j x, 0≤A j x) (q : ℝ) (hq0 : 0<q) (hq1 : q<1)
    (hM : ∀ n, (∫⁻ x, ENNReal.ofReal (A n x) ∂μ)=ENNReal.ofReal q)
    (d i : ℕ) {u : ℝ} (hu : 0≤u) (hu1 : u≤1) :
    let c := (1-q)/q
    cost μ (fun x => 1+u*(cap A c d i x-1)) (fun _ => 1) ≤
      cost μ (fun x => 1+u*(Z c i (fun j => A j x)-1)) (fun _ => 1) := by
  have h := RareActualStripCost.actual_capped_candidate_cost_le μ
    (fun j => A (i+j)) (fun j => hA (i+j))
    (hi.precomp (g := fun j => i+j) (fun _ _ => Nat.add_left_cancel))
    (fun j => hpos (i+j)) q hq0 hq1 (fun j => hM (i+j)) d hu hu1
  simpa only [cap_shift,Nat.add_zero,Z,Nat.zero_add] using h

theorem capped_group_to_stationary (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ j, Measurable (A j)) (hi : iIndepFun A μ)
    (hpos : ∀ j x, 0≤A j x) (q : ℝ) (hq0 : 0<q) (hq1 : q<1)
    (hM : ∀ n, (∫⁻ x, ENNReal.ofReal (A n x) ∂μ)=ENNReal.ofReal q)
    (d : ℕ) (G : Finset ℕ) {a K : ℝ} (ha : 0≤a) (hG : (G.card:ℝ)*a≤1) (hK : 0≤K)
    (hcost : ∀ i, cost μ (fun x => 1+((G.card:ℝ)*a)*
      (Z ((1-q)/q) i (fun j => A j x)-1)) (fun _ => 1) ≤ K) :
    cost μ (fun x => 1+∑ i ∈ G, a*(cap A ((1-q)/q) d i x-1)) (fun _ => 1) ≤ K := by
  classical
  by_cases h0 : G = ∅
  · simpa [h0,cost,sqH] using hK
  let c := (1-q)/q
  let z (i : ℕ) := cap A c d i
  have iz (i : ℕ) : Integrable (z i) μ := by
    let e (x : Ω) := Z c i (fun j => A j x)-z i x
    have he := (cap_stationary_L1 μ A hA hi hpos q hq0 hq1 hM d i).1
    have me : Measurable e :=
      ((measurable_Z c i).comp (Measurable.of_eval hA)).sub
        (cap_measurable A c (i+d) (fun j _ => hA j) d i le_rfl)
    have ie : Integrable e μ := he.mono' me.aestronglyMeasurable
      (ae_of_all _ (fun x => by simp only [e,z,c,Real.norm_eq_abs,le_refl]))
    have iZ := (single_visit_mean_one A hA hi hpos q hq0 hq1 hM i).1
    exact (iZ.sub ie).congr (ae_of_all _ (fun x => by dsimp [e,c]; ring))
  have hz (i : ℕ) (x : Ω) : 0≤z i x := cap_nonneg A hpos (div_nonneg (by linarith) hq0.le) d i x
  refine (affine_group_to_one μ G z iz hz ha hG).trans ?_
  have hg : 0 < (G.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
  calc
    _ ≤ (G.card:ℝ)⁻¹ * ∑ _i ∈ G, K := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ =>
        (capped_single_to_one μ A hA hi hpos q hq0 hq1 hM d i
          (mul_nonneg (Nat.cast_nonneg _) ha) hG).trans (hcost i))) (inv_nonneg.mpr hg.le)
    _ = K := by rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hg.ne',one_mul]
