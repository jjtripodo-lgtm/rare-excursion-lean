module

public import RareStationaryStripBounds
public import ExcursionGoldieOriginalLaw
public import ExcursionAffineDistribution

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace RareStationaryStripBounds
open RareRawStationaryBlock ExcursionPerpetuityAtRoot

theorem visit_law_stationary {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hi : iIndepFun A μ)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ) (c : ℝ) (i : ℕ) :
    μ.map (fun w => Z c i (fun j => A j w)) = μ.map (fun w => Z c 0 (fun j => A j w)) := by
  let f : (ℕ → ℝ) → ℝ := Z c 0
  have mf : Measurable f := measurable_Z c 0
  have ha := Measurable.of_eval hA
  have hb := Measurable.of_eval (fun j => hA (i+j))
  have e₁ : (fun w => Z c i (fun j => A j w)) = f ∘ (fun w j => A (i+j) w) := by
    funext w
    simp only [Z,f,Function.comp_apply,Nat.zero_add]
  rw [e₁,← Measure.map_map mf hb,map_iid_shift A hA hi hd i,Measure.map_map mf ha]
  rfl

theorem original_uniform_visit_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0≤A n w)
    (hi : iIndepFun A μ) (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hne : ¬ A 0 =ᵐ[μ] fun _ => (1:ℝ)) {k q : ℝ} (hk : 0<k) (hq : 0<q) (hq1 : q<1)
    (hkI : Integrable (fun w => (A 0 w)^k) μ) (hroot : (∫ w, (A 0 w)^k ∂μ)=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂μ,
      0 < A 0 w → Real.log (A 0 w) ∈ AddSubgroup.zmultiples b)) :
    ∃ K : ℝ, 0≤K ∧ ∀ i x, 0<x →
      μ {w | x<Z ((1-q)/q) i (fun j => A j w)} ≤ ENNReal.ofReal (K*x^(-k)) := by
  let c := (1-q)/q
  let X (w : Ω) := perpetuity A w-1
  let F (i : ℕ) (w : Ω) := Z c i (fun j => A j w)
  have hc : 0<c := div_pos (by linarith) hq
  have hdef (w : Ω) : F 0 w=c*X w := by simp [F,Z,X,perpetuity]
  obtain ⟨htail,K,hK,hKB⟩ := ExcursionRenewalEquation.iid_power_tail_and_uniform_bound
    A hA hn hi hd hne hk hkI hroot hna
  refine ⟨K*c^k,mul_nonneg hK.le (Real.rpow_nonneg hc.le _),fun i x hx => ?_⟩
  have eq : {w | x < F 0 w} = {w | x/c<X w} := by
    ext w
    change x<F 0 w ↔ x/c<X w
    rw [hdef,div_lt_iff₀ hc,mul_comm c]
  have h0 : (μ {w | x<F 0 w}).toReal≤(K*c^k)*x^(-k) := by
    rw [eq]
    exact (hKB (x/c) (div_pos hx hc)).trans_eq (by
      rw [Real.div_rpow hx.le hc.le,Real.rpow_neg hx.le,div_div_eq_mul_div,div_eq_mul_inv])
  have he : μ {w | x<F i w} = μ {w | x<F 0 w} := by
    have H := congrArg (fun P : Measure ℝ => P (Ioi x)) (visit_law_stationary μ A hA hi hd c i)
    have mF (j : ℕ) : Measurable (F j) :=
      (measurable_Z c j).comp (Measurable.of_eval hA)
    change (μ.map (F i)) (Ioi x) = (μ.map (F 0)) (Ioi x) at H
    rw [Measure.map_apply (mF i) measurableSet_Ioi,
      Measure.map_apply (mF 0) measurableSet_Ioi] at H
    exact H
  change μ {w | x<F i w} ≤ _
  rw [he,← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal h0
end RareStationaryStripBounds
