module

public import RareActualStripEnvelope
public import RareCanonicalGrouped

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace RareStationaryStripBounds
open RareRawStationaryBlock RareHellingerProduct RareBlockBudgets

noncomputable def nullTape {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] :=
  Measure.infinitePi (fun _ : ℕ => μ)

noncomputable def multiplier {Y : Type*} (q : ℝ) (r : Y → ℝ) (i : ℕ) (w : ℕ → Y) :=
  q*r (w i)

theorem original_tape_input {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (mr : Measurable r)
    (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    {q : ℝ} (hq : 0<q) (hq1 : q<1) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let A := multiplier q r
    (∀ i, Measurable (A i)) ∧ iIndepFun A P ∧
      (∀ i w, 0≤A i w) ∧ (∀ i, P.map (A i) = P.map (A 0)) ∧
      (∀ i, (∫⁻ w, ENNReal.ofReal (A i w) ∂P)=ENNReal.ofReal q) ∧
      (∀ i, ∀ᵐ w ∂P, 0 ≤ Z ((1-q)/q) i (fun j => A j w)) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A := multiplier q r
  have mA (i : ℕ) : Measurable (A i) := (mr.comp (measurable_pi_apply i)).const_mul _
  have iA : iIndepFun A P := iIndepFun_infinitePi (X := fun _ => fun y => q*r y)
    (fun _ => mr.const_mul q)
  have nA (i : ℕ) (w : ℕ → Y) : 0≤A i w := mul_nonneg hq.le (hr (w i))
  let g (y : Y) := q*r y
  have ae (i : ℕ) : P.map (A i) = μ.map g := by
    have mp := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i
    change P.map (g ∘ (fun w => w i)) = μ.map g
    rw [← Measure.map_map (mr.const_mul q) mp.measurable,mp.map_eq]
  have hm (i : ℕ) : (∫⁻ w, ENNReal.ofReal (A i w) ∂P)=ENNReal.ofReal q := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal x ∂P.map (A i) :=
        (lintegral_map measurable_id.ennreal_ofReal (mA i)).symm
      _ = ∫⁻ y, ENNReal.ofReal (g y) ∂μ := by
        rw [ae]
        exact lintegral_map measurable_id.ennreal_ofReal (show Measurable g from mr.const_mul q)
      _ = _ := by rw [← ofReal_integral_eq_lintegral_ofReal (ir.const_mul q)
          (ae_of_all μ fun y => mul_nonneg hq.le (hr y)),integral_const_mul,h1,mul_one]
  refine ⟨mA,iA,nA,fun i => (ae i).trans (ae 0).symm,hm,fun i => ?_⟩
  have hq' : ENNReal.ofReal q < 1 := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).2 hq1
  have ht := RareActualStripCost.positive_visit P (fun j => A (i+j))
    (fun j => mA (i+j)) (iA.precomp (g := fun j => i+j) (fun _ _ => Nat.add_left_cancel))
    (fun j => nA (i+j)) _ hq' (fun j => hm (i+j)) (c := (1-q)/q) (div_nonneg (by linarith) hq.le)
  simpa only [Z,Nat.zero_add] using ht

theorem original_root_strip_envelope {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (mr : Measurable r)
    (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    {q H k : ℝ} (hq : 0<q) (hq1 : q<1) (hH : 0≤H) (hk1 : 1<k) (hk2 : k≤2)
    (hne : ¬ (fun w => multiplier q r 0 w) =ᵐ[Measure.infinitePi (fun _ : ℕ => μ)] fun _ => (1:ℝ))
    (hkI : Integrable (fun w => (multiplier q r 0 w)^k) (Measure.infinitePi (fun _ : ℕ => μ)))
    (hroot : (∫ w, (multiplier q r 0 w)^k ∂Measure.infinitePi (fun _ : ℕ => μ))=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ),
      0 < multiplier q r 0 w → Real.log (multiplier q r 0 w) ∈ AddSubgroup.zmultiples b))
    (h : ℝ → ℝ) (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a∈Icc 0 H) :
    let A := multiplier q r
    let D := strip (2/(-Real.log q))
    let ρ (a : ℝ) := if k=2 then RareCriticalInnovation.ρ a else a^k
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ s : ℕ, s≤D a → ∀ i : ℕ,
      cost (Measure.infinitePi (fun _ : ℕ => μ))
        (fun w => 1+((s:ℝ)*(h a*a))*(Z ((1-q)/q) i (fun j => A j w)-1)) (fun _ => 1)
        ≤ C*(D a:ℝ)^2*ρ a := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A := multiplier q r
  let V (i : ℕ) (w : ℕ → Y) := Z ((1-q)/q) i (fun j => A j w)
  obtain ⟨mA,iA,nA,hd,hm,pos⟩ := original_tape_input μ r mr hr ir h1 hq hq1
  have mV (i : ℕ) : Measurable (V i) :=
    (measurable_Z ((1-q)/q) i).comp (Measurable.of_eval mA)
  obtain ⟨K,hK,hTail⟩ := original_uniform_visit_tail P A mA nA iA hd hne (by linarith : 0<k)
    hq hq1 hkI hroot hna
  by_cases he : k=2
  · subst k
    simpa only [ite_true] using critical_strip_envelope P V mV pos hq hq1 hH hK hTail h hE
  · have hk : k<2 := lt_of_le_of_ne hk2 he
    simpa only [he,ite_false] using heavy_strip_envelope P V mV pos hq hq1 hH hK hk1 hk hTail h hE

end RareStationaryStripBounds
