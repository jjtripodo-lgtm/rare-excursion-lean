module

public import RareRawFromCanonicalBlocks
public import RareScheduledVisibleFactor
public import RareCompactExperiment

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators
namespace RarePhysicalFamilyApprox
open RareSequenceComparison RareBlockBudgets

theorem canonicalBlocks_likelihood {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (mr : Measurable r)
    (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    {q a h : ℝ} (hq : 0<q) (hq1 : q<1) (ha : 0≤a) (hh : h ∈ Icc (0:ℝ) 1)
    (hd : 0 < strip (2/(-Real.log q)) a)
    (haB : (block a:ℝ)*a≤1/2) (n : ℝ → ℕ) (y₀ : Y) :
    canonicalBlocks μ r q a n h =
      RareGridComparison.reweight
        (Measure.pi (fun _ : Fin (n a/block a) => Measure.infinitePi (fun _ : ℕ => μ)))
        (fun w => ∏ i, (1+h*(a*RareRawStationaryBlock.block ((1-q)/q) 0
          (RareInteriorSchedule.interior q a) (fun j => q*r (w i j))))) := by
  let D := strip (2/(-Real.log q)) a
  let d := D-1
  have hD : d+1=D := by dsimp [d]; omega
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let m := RareInteriorSchedule.interior q a
  let z := retainedIncrement r a q m
  let U (w : ℕ → Y) := 1+h*z w
  have hm : m = block a-(d+1) := by rw [hD]; rfl
  have hz := stationaryVisibleFactor μ r mr hr ir h1 ha hq hq1 (block a) d haB y₀
  dsimp only at hz
  rw [← hm] at hz
  have iU : Integrable U P := (integrable_const (1:ℝ)).add (hz.2.1.const_mul h)
  have uU : (∫ w, U w ∂P)=1 := by
    have iz : Integrable z P := hz.2.1
    have ez : (∫ w,z w ∂P) = 0 := hz.2.2
    change (∫ w, 1+h*z w ∂P) = 1
    rw [integral_add (integrable_const (1:ℝ)) (iz.const_mul h),integral_const_mul,ez]
    simp
  have pU (w) : 0≤U w := by
    dsimp only [U]
    have hn := mul_le_mul_of_nonneg_left (hz.1 w) hh.1
    nlinarith [hh.2]
  have he (w : ℕ → Y) :
      RareAncillaryPadding.stationaryAffine r (h*a) q (Finset.range m) w = U w :=
    retained_affine_eq r a h q m w
  unfold canonicalBlocks RareGridComparison.reweight
  change Measure.pi (fun _ : Fin (n a/block a) => P.withDensity
    (fun w => ENNReal.ofReal (RareAncillaryPadding.stationaryAffine r (h*a) q (Finset.range m) w))) = _
  simp_rw [he]
  rw [RareRawProductStrip.pi_withDensity_joint (fun _ : Fin (n a/block a) => P)
    (fun _ => U) (fun _ => iU) (fun _ => pU) (fun _ => uU)]
  apply withDensity_congr_ae
  have haez := retainedIncrement_ae_block μ r mr hr ir h1 hq hq1 a m
  let I := Fin (n a/block a)
  have each (i : I) : ∀ᵐ w ∂Measure.pi (fun _ : I => P),
      z (w i) = a*RareRawStationaryBlock.block ((1-q)/q) 0 m (fun j => q*r (w i j)) :=
    (measurePreserving_eval (fun _ : I => P) i).quasiMeasurePreserving.ae haez
  have all : ∀ᵐ w ∂Measure.pi (fun _ : I => P), ∀ i : I,
      z (w i) = a*RareRawStationaryBlock.block ((1-q)/q) 0 m (fun j => q*r (w i j)) :=
    ae_all_iff.2 each
  filter_upwards [all] with w hw
  change ∀ i : I, z (w i) = a*RareRawStationaryBlock.block ((1-q)/q) 0 m
    (fun j => q*r (w i j)) at hw
  simp only [RareRawProductStrip.joint,U,hw]
  rfl

end RarePhysicalFamilyApprox
