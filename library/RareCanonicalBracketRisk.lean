module

public import RareCanonicalCompactScaled
public import RareObservedAffineMinimax

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal BigOperators
namespace RarePhysicalFamilyApprox
open RareBlockBudgets RareRandomizedRiskTransfer RareObservedAffineMinimax
noncomputable section

theorem canonical_factor_prob_value {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ)
    (mr : Measurable r) (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y,r y ∂μ)=1)
    (y₀ : Y) (n : ℝ → ℕ) {a q H b c : ℝ} (hq : 0<q) (hq1 : q<1)
    (ha : 0≤a) (hHp : 0<H) (hb : 0≤b) (hbc : b≤c) (hc : c≤H)
    (hd : 0 < strip (2/(-Real.log q)) a)
    (haB : (block a:ℝ)*(H*a)≤1/2) :
  let P := Measure.infinitePi (fun _ : ℕ => μ)
    let N := n a/block a
    let m := RareInteriorSchedule.interior q a
    let z := retainedIncrement r (H*a) q m
    (∀ h ∈ Icc 0 H, IsProbabilityMeasure (canonicalBlocks μ r q a n h)) ∧
    value (canonicalBlocks μ r q a n 0) (fun t : Icc b c => canonicalBlocks μ r q a n t) =
      ∫ w, min 1 (∏ i : Fin N, (1+(b/H)*z (w i))) ∂Measure.pi (fun _ : Fin N => P) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let N := n a/block a
  let m := RareInteriorSchedule.interior q a
  let z := retainedIncrement r (H*a) q m
  let d := strip (2/(-Real.log q)) a
  have hm : m=block a-d := rfl
  have hz : (∀ w, -(1/2:ℝ) ≤ z w) ∧ Integrable z P ∧ (∫ w,z w ∂P)=0 := by
    have hed : d-1+1=d := by dsimp [d] at *; omega
    have hz := stationaryVisibleFactor μ r mr hr ir h1 (mul_nonneg hHp.le ha) hq hq1
      (block a) (d-1) haB y₀
    simpa only [z,hm,hed] using hz
  have mz : Measurable z := retainedIncrement_measurable r mr _ _ _
  have hbP (h) (hh : h ∈ Icc 0 H) : ∀ᵐ w ∂P, 0 ≤ 1+(h/H)*z w :=
    ae_of_all _ fun w => RareVisibleModulus.affine_nonneg (div_nonneg hh.1 hHp.le)
      ((div_le_one hHp).2 hh.2) (hz.1 w)
  have hf (h : ℝ) (hh : h ∈ Icc 0 H) :
      canonicalBlocks μ r q a n h = Measure.pi (fun _ : Fin N => obsTilt P z (h/H)) := by
    unfold canonicalBlocks obsTilt
    apply congrArg (fun w : Fin N → Measure (ℕ → Y) => Measure.pi w)
    funext i
    congr 1
    funext w
    rw [show h*a=(h/H)*(H*a) by field_simp]
    have hp : 0 ≤ 1+(h/H)*z w := RareVisibleModulus.affine_nonneg
      (div_nonneg hh.1 hHp.le) ((div_le_one hHp).2 hh.2) (hz.1 w)
    change ENNReal.ofReal (RareAncillaryPadding.stationaryAffine r ((h/H)*(H*a)) q (Finset.range m) w) =
      ENNReal.ofReal (RareFiniteMinimax.weight (h/H) (z w))
    simpa only [RareFiniteMinimax.weight,max_eq_right hp,z] using congrArg ENNReal.ofReal (retained_affine_eq r (H*a) (h/H) q m w)
  refine ⟨fun h hh => ?_,?_⟩
  · rw [hf h hh]
    let (_ : Fin N) := obsTilt_probability P z mz hz.2.1 hz.2.2 (h/H) (hbP h hh)
    infer_instance
  · have h0 : canonicalBlocks μ r q a n 0 = Measure.pi (fun _ : Fin N => P) := by
      rw [hf 0 ⟨le_rfl,hHp.le⟩]
      simp [obsTilt,RareFiniteMinimax.weight, show (fun _ : ℕ → Y => (1:ℝ≥0∞)) = 1 by rfl]
    rw [h0]
    have hcanon (t : Icc b c) :
        canonicalBlocks μ r q a n t = Measure.pi (fun _ : Fin N => obsTilt P z ((t:ℝ)/H)) :=
      hf t ⟨hb.trans t.property.1,t.property.2.trans hc⟩
    simp_rw [hcanon]
    have hp (w : ℕ → Y) : 0 ≤ 1+(b/H)*z w := RareVisibleModulus.affine_nonneg
      (div_nonneg hb hHp.le) ((div_le_one hHp).2 (hbc.trans hc)) (hz.1 w)
    simpa only [RareFiniteMinimax.likelihood,RareFiniteMinimax.weight,max_eq_right (hp _)] using obs_affine_product_value P z mz hz.2.1 hz.2.2 N (fun t : Icc b c => (t:ℝ)/H)
      ⟨b,le_rfl,hbc⟩ (div_nonneg hb hHp.le) (fun t => div_le_div_of_nonneg_right t.property.1 hHp.le)
      (fun t => hbP t ⟨hb.trans t.property.1,t.property.2.trans hc⟩)

end
end RarePhysicalFamilyApprox
