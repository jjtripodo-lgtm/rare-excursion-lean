module

public import ExcursionNF

@[expose] public section

open MeasureTheory ProbabilityTheory Set
namespace ExcursionNF
open ExcursionManuscriptCoupling

theorem map_fresh_first {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))) {κ : ℝ} (hk : 0 < κ)
    (hki : Integrable (fun x => (A 0 x)^κ) μ) (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    Measure.map (V A t n) (μ.prod μ) = Measure.map (stationaryY A t) μ := by
  have jm := actual_joint_nfresh μ A hA ha hi hd hnot hk hki hroot t ht n
  have mV := measurable_V A hA ha ht n
  have mY : Measurable (stationaryY A t) :=
    ExcursionNonlinearStationary.limit_measurable ht _ (fun i => hA (i+1)) (fun i x => ha (i+1) x)
  have mU := measurable_U A hA t n
  have mS : Measurable (fun x => (stationaryY A t x,t*tailX A x)) :=
    mY.prodMk (measurable_const.mul (measurable_tailX A hA))
  change Measure.map (Prod.fst ∘ (fun z => (V A t n z,U A t n z))) (μ.prod μ) =
    Measure.map (Prod.fst ∘ (fun x => (stationaryY A t x,t*tailX A x))) μ
  rw [← Measure.map_map measurable_fst (mV.prodMk mU),← Measure.map_map measurable_fst mS,jm]

theorem map_fresh_second {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))) {κ : ℝ} (hk : 0 < κ)
    (hki : Integrable (fun x => (A 0 x)^κ) μ) (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    Measure.map (U A t n) (μ.prod μ) = Measure.map (fun x => t*tailX A x) μ := by
  have jm := actual_joint_nfresh μ A hA ha hi hd hnot hk hki hroot t ht n
  have mV := measurable_V A hA ha ht n
  have mY : Measurable (stationaryY A t) :=
    ExcursionNonlinearStationary.limit_measurable ht _ (fun i => hA (i+1)) (fun i x => ha (i+1) x)
  have mU := measurable_U A hA t n
  have mS : Measurable (fun x => (stationaryY A t x,t*tailX A x)) :=
    mY.prodMk (measurable_const.mul (measurable_tailX A hA))
  change Measure.map (Prod.snd ∘ (fun z => (V A t n z,U A t n z))) (μ.prod μ) =
    Measure.map (Prod.snd ∘ (fun x => (stationaryY A t x,t*tailX A x))) μ
  rw [← Measure.map_map measurable_snd (mV.prodMk mU),← Measure.map_map measurable_snd mS,jm]

theorem actual_U_uniform_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))) {κ : ℝ} (hk : 0 < κ)
    (hki : Integrable (fun x => (A 0 x)^κ) μ) (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c)) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ n : ℕ, ∀ x > 0,
      ((μ.prod μ) {z | x < U A t n z}).toReal ≤ K*t^κ/x^κ := by
  obtain ⟨K,hK,hB⟩ := actual_tail_uniform μ A hA ha hi hd hnot hk hki hroot hna
  refine ⟨K,hK,?_⟩
  intro t ht n x hx
  have e := congrArg (fun ν : Measure ℝ => ν (Ioi x))
    (map_fresh_second μ A hA ha hi hd hnot hk hki hroot t ⟨ht.1.le,ht.2⟩ n)
  have mU := measurable_U A hA t n
  have mX : Measurable (fun u => t*tailX A u) := measurable_const.mul (measurable_tailX A hA)
  rw [Measure.map_apply mU measurableSet_Ioi, Measure.map_apply mX measurableSet_Ioi] at e
  change (μ.prod μ) {z | x < U A t n z} = μ {u | x < t*tailX A u} at e
  have hset : {u | x < t*tailX A u} = {u | x/t < tailX A u} := by
    ext u
    simp only [mem_ofPred_eq]
    rw [div_lt_iff₀ ht.1, mul_comm]
  rw [e,hset]
  have h := hB (x/t) (div_pos hx ht.1)
  rw [Real.div_rpow hx.le ht.1.le, div_div_eq_mul_div] at h
  exact h

end ExcursionNF
