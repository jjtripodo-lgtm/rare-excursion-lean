module

public import RareRootRawProjection
public import RareRegularVariance
public import RareAffineScoreCovariance

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace RarePhysicalFamilyApprox
open RareStationaryStripBounds RareRawStationaryBlock ExcursionPerpetuityAtRoot

-- Bounded elaboration for the exact raw law and original finite-variance score.
set_option maxHeartbeats 700000 in
theorem original_regular_stationary_projection {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) (n : ℝ → ℕ) (h : ℝ → ℝ) {q H τ : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0≤H)
    (hi₂ : Integrable (fun y => (q*r y)^2) μ) (hm₂ : (∫ y, (q*r y)^2 ∂μ)<1)
    (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a∈Icc 0 H)
    (hT : Tendsto (fun a => (n a:ℝ)*a^2) (𝓝[>] (0:ℝ)) (𝓝 τ)) :
    uniformStationaryProjection μ ν r q n h := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A := multiplier q r
  let Z₀ (i : ℕ) (w : ℕ → Y) := Z ((1-q)/q) i (fun j => A j w)
  let c := (1-q)/q
  let R₂ := ∫ y, (q*r y)^2 ∂μ
  obtain ⟨mA,iA,nA,hd,hm,pos⟩ := original_tape_input μ r mr hr ir h1 hq hq1
  have mZ (i : ℕ) : Measurable (Z₀ i) :=
    (measurable_Z c i).comp (Measurable.of_eval mA)
  let f (w : ℕ → Y) := w 0
  have mp : MeasurePreserving f P μ := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0
  have iA₁ : Integrable (A 0) P := mp.integrable_comp_of_integrable (ir.const_mul q)
  have iA₂ : Integrable (fun w => (A 0 w)^2) P := mp.integrable_comp_of_integrable hi₂
  have hqA : (∫ w, A 0 w ∂P)=q := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (nA 0)) (mA 0).aestronglyMeasurable,
      hm, ENNReal.toReal_ofReal hq.le]
  have hR₂ : (∫ w, (A 0 w)^2 ∂P)=R₂ := by
    change (∫ w, (q*r (f w))^2 ∂P)=_
    rw [← integral_map (f := fun y => (q*r y)^2) (φ := f) mp.measurable.aemeasurable
      ((mr.const_mul q).pow_const 2).aestronglyMeasurable,mp.map_eq]
  have iZ (i : ℕ) : Integrable (fun w => (Z₀ i w-1)^2) P := by
    have hv := (RareAffineScoreCovariance.covariance P A mA nA iA hd iA₁ iA₂ hqA hR₂ hq1 hm₂ i 0).2.1 i
    have hx : MemLp (fun w => Z₀ i w-1) 2 P := by
      have e : (fun w => Z₀ i w-1) = c • RareAffineScoreCovariance.visit A i - fun _ => c+1 := by
        funext w
        simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Z₀,Z,RareAffineScoreCovariance.visit]
        change c*(perpetuity (fun j => A (i+j)) w-1)-1 =
          c*perpetuity (fun j => A (i+j)) w-(c+1)
        ring
      rw [e]
      exact (hv.const_smul _).sub (memLp_const _)
    exact (memLp_two_iff_integrable_sq ((mZ i).sub_const (1:ℝ)).aestronglyMeasurable).1 hx
  let K := ∫ w, (Z₀ 0 w-1)^2 ∂P
  have hKU (i : ℕ) : (∫ w, (Z₀ i w-1)^2 ∂P)≤K := by
    let g (x : ℝ) := (x-1)^2
    have mg : Measurable g := by unfold g; fun_prop
    change (∫ w, g (Z₀ i w) ∂P)≤∫ w, g (Z₀ 0 w) ∂P
    rw [← integral_map (φ := Z₀ i) (f := g) (mZ i).aemeasurable mg.aestronglyMeasurable,
      show P.map (Z₀ i) = P.map (Z₀ 0) from visit_law_stationary P A mA iA hd c i,
      integral_map (mZ 0).aemeasurable mg.aestronglyMeasurable]
  have hKn : 0≤K := integral_nonneg (fun _ => sq_nonneg _)
  obtain ⟨C,hC,hcost⟩ := regular_strip_envelope P Z₀ mZ pos hq hq1 hH hKn iZ hKU h hE
  obtain ⟨R,hR,hqR,hRN⟩ := observable_lp_of_multiplier_moment μ r mr hr hq
      (s := 2) (by norm_num) (by simpa only [Real.rpow_two] using hi₂)
      (by simpa only [Real.rpow_two] using hm₂)
  let ρ (a : ℝ) := a^2
  have hρ : ∀ᶠ a in 𝓝[>] (0:ℝ), a^2≤ρ a := Eventually.of_forall fun _ => le_rfl
  have hb : Tendsto (fun a => (RareBlockBudgets.block a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [ρ,Real.rpow_two] using heavy_block_exposure_zero (k:=2) (by norm_num)
  apply raw_stationary_projection_limit μ ν r mr hr ir h1 y₀ n h ρ hq hq1 hH hT hρ hE
  apply canonical_raw_to_affine_uniform μ ν r mr ir hr h1 hν y₀ n h ρ hq hq1 hH hR hqR hC
    (p := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hRN) hT hρ hE hb
  exact hcost
end RarePhysicalFamilyApprox
