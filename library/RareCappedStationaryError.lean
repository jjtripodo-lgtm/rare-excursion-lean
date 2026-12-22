module

public import RareActualStripCost
public import Mathlib.Probability.Independence.Integration

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
namespace RareActualCappedVisit
open RareRawStationaryBlock
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Replacing a capped visit by its stationary score costs at most twice the
mean prefix likelihood. The unobserved continuation is not conditioned on. -/
theorem cap_stationary_L1_head (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ j, Measurable (A j)) (hi : iIndepFun A μ)
    (hpos : ∀ j x, 0≤A j x) (q : ℝ) (hq0 : 0<q) (hq1 : q<1)
    (hM : ∀ n, (∫⁻ x, ENNReal.ofReal (A n x) ∂μ)=ENNReal.ofReal q) (d : ℕ) :
    let c := (1-q)/q
    let e := fun x => |Z c 0 (fun j => A j x) - cap A c d 0 x|
    Integrable e μ ∧ (∫ x, e x ∂μ) ≤ 2*q^d := by
  dsimp only
  let c := (1-q)/q
  let Q := pref A d 0
  let T (x : Ω) := Z c d (fun j => A j x)
  let U (x : Ω) := |T x-1|
  let W (x : Ω) (j : Fin d) := A j x
  let F (x : Fin d → ℝ) := ∏ j : Fin d, x j
  let G (x : ℝ) := |x-1|
  have mF : Measurable F := Finset.measurable_prod _ (fun j _ => measurable_pi_apply j)
  have mG : Measurable G := by simpa [G,Real.norm_eq_abs] using (measurable_id.sub_const (1:ℝ)).norm
  have hQ : F ∘ W = Q := by
    funext x
    simpa only [F,W,Q,pref,Function.comp_apply,Nat.zero_add] using
      Fin.prod_univ_eq_prod_range (fun j => A j x) d
  have hI : IndepFun Q U μ := by
    have hh := (right_edge_independent A hA hi c d).symm.comp mF mG
    rw [hQ] at hh
    exact hh
  have hq' : ENNReal.ofReal q < 1 := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).2 hq1
  have hQn (x : Ω) : 0≤Q x := Finset.prod_nonneg (fun j _ => hpos (0+j) x)
  have hQm : Measurable Q := Finset.measurable_prod _ (fun j _ => hA (0+j))
  have hprod : (∫⁻ x, ENNReal.ofReal (Q x) ∂μ) = (ENNReal.ofReal q)^d := by
    simpa only [Q,pref,Nat.zero_add,Real.rpow_one] using
      ExcursionPrefixAE.iid_prefix_moment μ A 1 (by norm_num) hA hpos hi
      (ENNReal.ofReal q) (by simpa only [Real.rpow_one] using hM) d
  have hQi : Integrable Q μ :=
    ⟨hQm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all μ hQn)).2 (hprod ▸ ENNReal.pow_lt_top ENNReal.ofReal_lt_top)⟩
  have hQ1 : (∫ x, Q x ∂μ)=q^d := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hQn) hQm.aestronglyMeasurable,
      hprod,ENNReal.toReal_pow,ENNReal.toReal_ofReal hq0.le]
  obtain ⟨hT,hT1⟩ := single_visit_mean_one A hA hi hpos q hq0 hq1 hM d
  have hTn : ∀ᵐ x ∂μ, 0≤T x := by
    have hB := RareActualStripCost.positive_visit μ (fun j => A (d+j))
      (fun j => hA (d+j)) (hi.precomp (g := fun j => d+j) (fun _ _ => Nat.add_left_cancel))
      (fun j => hpos (d+j)) _ hq' (fun j => hM (d+j)) (c := c) (by positivity)
    simpa [T,Z,Nat.zero_add] using hB
  have hUi : Integrable U μ := (hT.sub (integrable_const 1)).abs
  have hU1 : (∫ x, U x ∂μ) ≤ 2 := by
    have hm : ∀ᵐ x ∂μ, U x ≤ T x+1 := hTn.mono fun x hx =>
      (abs_sub _ _).trans_eq (by simp [abs_of_nonneg hx])
    have hh := integral_mono_ae hUi (hT.add (integrable_const 1)) hm
    change (∫ x, U x ∂μ) ≤ ∫ x, T x+1 ∂μ at hh
    rw [integral_add hT (integrable_const 1),hT1] at hh
    norm_num at hh ⊢; exact hh
  have hEq : (fun x => |Z c 0 (fun j => A j x)-cap A c d 0 x|) =ᵐ[μ] Q*U := by
    filter_upwards [diff_cap μ A hA hi hpos (ENNReal.ofReal q) hq' hM c d 0] with x hx
    rw [hx,abs_mul,abs_of_nonneg (hQn x)]
    simp only [Nat.zero_add,Pi.mul_apply,U,T]
  have hprodI : Integrable (Q*U) μ := hI.integrable_mul hQi hUi
  refine ⟨hprodI.congr hEq.symm,?_⟩
  rw [integral_congr_ae hEq,hI.integral_mul_eq_mul_integral hQi.aestronglyMeasurable hUi.aestronglyMeasurable,hQ1]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hU1 (pow_nonneg hq0.le _)

omit [MeasurableSpace Ω] in
theorem cap_shift (A : ℕ → Ω → ℝ) (c : ℝ) (d i j : ℕ) :
    cap (fun k => A (i+k)) c d j = cap A c d (i+j) := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    funext x
    rw [cap,cap,ih (j+1),Nat.add_assoc]

theorem cap_stationary_L1 (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ j, Measurable (A j)) (hi : iIndepFun A μ)
    (hpos : ∀ j x, 0≤A j x) (q : ℝ) (hq0 : 0<q) (hq1 : q<1)
    (hM : ∀ n, (∫⁻ x, ENNReal.ofReal (A n x) ∂μ)=ENNReal.ofReal q) (d i : ℕ) :
    let c := (1-q)/q
    let e := fun x => |Z c i (fun j => A j x) - cap A c d i x|
    Integrable e μ ∧ (∫ x, e x ∂μ) ≤ 2*q^d := by
  have h := cap_stationary_L1_head μ (fun j => A (i+j)) (fun j => hA (i+j))
    (hi.precomp (g := fun j => i+j) (fun _ _ => Nat.add_left_cancel))
    (fun j => hpos (i+j)) q hq0 hq1 (fun j => hM (i+j)) d
  simpa only [cap_shift,Nat.add_zero,Z,Nat.zero_add] using h

theorem cap_group_stationary_L1 (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ j, Measurable (A j)) (hi : iIndepFun A μ)
    (hpos : ∀ j x, 0≤A j x) (q : ℝ) (hq0 : 0<q) (hq1 : q<1)
    (hM : ∀ n, (∫⁻ x, ENNReal.ofReal (A n x) ∂μ)=ENNReal.ofReal q)
    (d : ℕ) (G : Finset ℕ) {a : ℝ} (ha : 0≤a) :
    let c := (1-q)/q
    let L (x : Ω) := 1+∑ i ∈ G, a*(cap A c d i x-1)
    let V (x : Ω) := 1+∑ i ∈ G, a*(Z c i (fun j => A j x)-1)
    (∫ x, |V x-L x| ∂μ) ≤ 2*(G.card:ℝ)*a*q^d := by
  dsimp only
  let c := (1-q)/q
  let E (i : ℕ) (x : Ω) := Z c i (fun j => A j x)-cap A c d i x
  have hI (i : ℕ) : Integrable (fun x => |E i x|) μ :=
    (cap_stationary_L1 μ A hA hi hpos q hq0 hq1 hM d i).1
  have hiE (i : ℕ) : Integrable (E i) μ := by
    refine (hI i).mono' ?_ (ae_of_all _ fun x => by simp [Real.norm_eq_abs])
    exact (((measurable_Z c i).comp (Measurable.of_eval hA)).sub
      (cap_measurable A c (i+d) (fun j _ => hA j) d i le_rfl)).aestronglyMeasurable
  have eq (x : Ω) :
      (1+∑ i ∈ G, a*(Z c i (fun j => A j x)-1)) -
        (1+∑ i ∈ G, a*(cap A c d i x-1)) = ∑ i ∈ G, a*E i x := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by dsimp [E]; ring)
  rw [show (fun x => |(1+∑ i ∈ G, a*(Z c i (fun j => A j x)-1)) -
      (1+∑ i ∈ G, a*(cap A c d i x-1))|) = (fun x => |∑ i ∈ G, a*E i x|)
    from funext (fun x => congrArg abs (eq x))]
  have hsum : Integrable (fun x => ∑ i ∈ G, a*E i x) μ :=
    integrable_finsetSum G fun i _ => (hiE i).const_mul a
  have hm : ∀ᵐ x ∂μ, |∑ i ∈ G, a*E i x| ≤ ∑ i ∈ G, a*|E i x| := ae_of_all _ (fun x => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    exact Finset.sum_congr rfl (fun i _ => by rw [abs_mul,abs_of_nonneg ha]))
  calc
    _ ≤ ∫ x, ∑ i ∈ G, a*|E i x| ∂μ :=
      integral_mono_ae hsum.abs (integrable_finsetSum _ (fun i _ => (hI i).const_mul a)) hm
    _ = ∑ i ∈ G, a*(∫ x, |E i x| ∂μ) := by
      rw [integral_finsetSum _ (fun i _ => (hI i).const_mul a)]
      exact Finset.sum_congr rfl (fun i _ => integral_const_mul a _)
    _ ≤ ∑ _i ∈ G, a*(2*q^d) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (cap_stationary_L1 μ A hA hi hpos q hq0 hq1 hM d i).2 ha
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring
end RareActualCappedVisit
