module

public import RareStripGroupEnvelope
public import RarePhysicalCapStationary

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace RareGroupLikelihood
open RareGroupEnvelope RareHellingerProduct RareActualCappedVisit RareRawStationaryBlock
variable {Y : Type*} [MeasurableSpace Y]

def observedPrefix (n : ℕ) (w : ℕ → Y) : Fin n → Y := fun i => w i
theorem observedPrefix_law (μ : Measure Y) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (observedPrefix n) (Measure.infinitePi (fun _ : ℕ => μ))
      (Measure.pi (fun _ : Fin n => μ)) := by
  let e : (Finset.range n : Finset ℕ) ≃ Fin n :=
    ⟨fun i => ⟨i,Finset.mem_range.mp i.property⟩,
      fun i => ⟨i,Finset.mem_range.mpr i.isLt⟩, fun _ => rfl,fun _ => rfl⟩
  have h₁ : MeasurePreserving (Finset.range n).restrict
      (Measure.infinitePi (fun _ : ℕ => μ))
      (Measure.pi (fun _ : (Finset.range n : Finset ℕ) => μ)) :=
    ⟨Measurable.of_eval (fun i => measurable_pi_apply (i:ℕ)),Measure.infinitePi_map_restrict _⟩
  exact (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => μ) e).comp h₁

/-- The same strip envelope bounds the physical finite affine score: the iid
continuation is an independent extension of precisely its original null law. -/
theorem physical_strip_affine_cost
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (mr : Measurable r)
    (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    {q : ℝ} (hq : 0<q) (hq1 : q<1) (d n : ℕ) (S : Finset ℕ) (y₀ : Y)
    (hfit : ∀ i∈S, i+(d+1)≤n) {a K : ℝ} (ha : 0≤a)
    (hS : (S.card:ℝ)*a≤1) (hK : 0≤K)
    (hcost : ∀ i, cost (Measure.infinitePi (fun _ : ℕ => μ))
      (fun w => 1+((S.card:ℝ)*a)*(Z ((1-q)/q) i (fun j => q*r (w j))-1)) (fun _ => 1) ≤ K) :
    cost (Measure.pi (fun _ : Fin n => μ))
      (fun y => 1+∑ i ∈ S, a*(single (canonicalWeight q d) (fun (l : Fin (d+1)) => (l:ℕ)+1)
        r i (extendWord y₀ n y)-1)) (fun _ => 1) ≤ K := by
  let μI := Measure.infinitePi (fun _ : ℕ => μ)
  let A (j : ℕ) (w : ℕ → Y) := q*r (w j)
  let p := canonicalWeight q d
  let len := fun (l : Fin (d+1)) => (l:ℕ)+1
  let v (y : Fin n → Y) := 1+∑ i ∈ S, a*(single p len r i (extendWord y₀ n y)-1)
  have mA (j : ℕ) : Measurable (A j) := (mr.comp (measurable_pi_apply j)).const_mul _
  have iA : iIndepFun A μI := iIndepFun_infinitePi (X := fun _ => fun y => q*r y)
    (fun _ => mr.const_mul q)
  have hAn (j : ℕ) (w : ℕ → Y) : 0≤A j w := mul_nonneg hq.le (hr (w j))
  have hM (j : ℕ) : (∫⁻ w, ENNReal.ofReal (A j w) ∂μI) = ENNReal.ofReal q := by
    have mm : Measurable (fun y : Y => ENNReal.ofReal (q*r y)) := (mr.const_mul q).ennreal_ofReal
    have me : Measurable (fun w : ℕ → Y => w j) := measurable_pi_apply j
    have hmap : Measure.map (fun w : ℕ → Y => w j) μI = μ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).map_eq
    calc
      _ = ∫⁻ y, ENNReal.ofReal (q*r y) ∂Measure.map (fun w : ℕ → Y => w j) μI :=
        (lintegral_map mm me).symm
      _ = ENNReal.ofReal q := by
        rw [hmap, ← ofReal_integral_eq_lintegral_ofReal (ir.const_mul q)
          (ae_of_all _ fun y => mul_nonneg hq.le (hr y)), integral_const_mul,h1,mul_one]
  have h := RareStripGroupEnvelope.capped_group_to_stationary μI A mA iA hAn q hq hq1 hM
    (d+1) S ha hS hK hcost
  have hs (w : ℕ → Y) (i : ℕ) (hi : i∈S) :
      single p len r i (extendWord y₀ n (observedPrefix n w)) =
        cap A ((1-q)/q) (d+1) i w := by
    rw [← canonical_single r q hq.ne' d i w]
    apply Finset.sum_congr rfl
    intro l _
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hd := Finset.mem_range.mp hj
    have hl := l.isLt
    have hn : i+j<n := by have := hfit i hi; dsimp [len] at hd; omega
    simp [extendWord,observedPrefix,hn]
  have hv (w : ℕ → Y) : v (observedPrefix n w) =
      1+∑ i ∈ S, a*(cap A ((1-q)/q) (d+1) i w-1) := by
    unfold v
    congr 1
    exact Finset.sum_congr rfl (fun i hi => by rw [hs w i hi])
  have mp := observedPrefix_law μ n
  have mExt : Measurable (extendWord y₀ n) := Measurable.of_eval fun k => by
    by_cases hk : k<n
    · simpa [extendWord,hk] using (measurable_pi_apply (⟨k,hk⟩ : Fin n) :
        Measurable (fun y : Fin n → Y => y ⟨k,hk⟩))
    · simp [extendWord,hk,measurable_const]
  have ms (i : ℕ) : Measurable (single p len r i) :=
    Finset.measurable_sum _ (fun l _ => measurable_const.mul (RareGroupComponentLp.measurable_visit r mr i (len l)))
  have mv : Measurable v := measurable_const.add (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (((ms i).comp mExt).sub measurable_const))
  change cost _ v (fun _ => 1) ≤ K
  unfold cost at h ⊢
  have mH : Measurable (fun y : Fin n → Y => RareStripHellinger.sqH (v y) 1) :=
    (mv.sqrt.sub measurable_const).pow_const 2
  rw [← mp.map_eq,integral_map (f := fun y : Fin n → Y => RareStripHellinger.sqH (v y) 1)
    mp.measurable.aemeasurable mH.aestronglyMeasurable]
  simpa only [hv] using h
end RareGroupLikelihood
