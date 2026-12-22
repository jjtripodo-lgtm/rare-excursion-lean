module

public import RareRawStationaryPaddingLimit
public import RareRegularRawProjection

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace RarePhysicalFamilyApprox
open RareBlockBudgets RareStationaryStripBounds RareRawStationaryBlock ExcursionPerpetuityAtRoot

-- Assemble the reverse, parameter-independent kernel with the original root estimates.
set_option maxHeartbeats 700000 in
theorem original_root_stationary_padding {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) (n : ℝ → ℕ) (h : ℝ → ℝ) {q H k τ : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0≤H) (hk1 : 1<k) (hk2 : k≤2)
    (hne : ¬ (fun w => multiplier q r 0 w) =ᵐ[Measure.infinitePi (fun _ : ℕ => μ)] fun _ => (1:ℝ))
    (hkI : Integrable (fun w => (multiplier q r 0 w)^k) (Measure.infinitePi (fun _ : ℕ => μ)))
    (hroot : (∫ w, (multiplier q r 0 w)^k ∂Measure.infinitePi (fun _ : ℕ => μ))=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ),
      0 < multiplier q r 0 w → Real.log (multiplier q r 0 w) ∈ AddSubgroup.zmultiples b))
    (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a∈Icc 0 H)
    (hT : Tendsto (fun a => (n a:ℝ)*(if k=2 then RareCriticalInnovation.ρ a else a^k))
      (𝓝[>] (0:ℝ)) (𝓝 τ)) :
    uniformStationaryPadding μ ν r q n h := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let S := (1+k)/2
  let p := ENNReal.ofReal S
  let ρ (a : ℝ) := if k=2 then RareCriticalInnovation.ρ a else a^k
  have hS1 : 1<S := by dsimp [S]; linarith
  have hSk : S<k := by dsimp [S]; linarith
  have hS2 : S≤2 := by linarith
  have pe : p.toReal=S := ENNReal.toReal_ofReal (zero_le_one.trans hS1.le)
  have hp : 1≤p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hS1.le
  have mf : Measurable (fun y : Y => (q*r y)^k) :=
    (Real.continuous_rpow_const (by linarith : 0≤k)).measurable.comp (mr.const_mul q)
  let w0 (w : ℕ → Y) := w 0
  have m0 : Measurable w0 := measurable_pi_apply 0
  have MP : MeasurePreserving w0 P μ := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0
  have hne' : ¬ (fun y => q*r y) =ᵐ[μ] fun _ => (1:ℝ) := by
    intro H
    exact hne (MP.quasiMeasurePreserving.ae H)
  have hki' : Integrable (fun y => (q*r y)^k) μ := (MP.integrable_comp mf.aestronglyMeasurable).1 hkI
  have hk1' : (∫ y, (q*r y)^k ∂μ)=1 := by
    rw [← MP.map_eq,integral_map (f := fun y => (q*r y)^k) m0.aemeasurable mf.aestronglyMeasurable]
    exact hroot
  obtain ⟨R,hR,hqR,hRN⟩ := observable_subroot_lp μ r mr hr hq (zero_lt_one.trans hS1) hSk hne' hki' hk1'
  obtain ⟨K,hK,hcost⟩ := original_root_strip_envelope μ r mr hr ir h1 hq hq1 hH hk1 hk2
    hne hkI hroot hna h hE
  have hρ : ∀ᶠ a in 𝓝[>] (0:ℝ), a^2≤ρ a := by
    by_cases he : k=2
    · simpa [ρ,he,RareCriticalInnovation.ρ,ℓ] using critical_exposure_lower
    · simpa [ρ,he] using heavy_exposure_lower hk2
  have hρB : Tendsto (fun a => (RareBlockBudgets.block a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    by_cases he : k=2
    · simpa [ρ,he] using critical_block_exposure_zero
    · simpa [ρ,he] using heavy_block_exposure_zero hk1.le
  apply raw_stationary_padding_limit μ ν r mr hr ir h1 y₀ n h ρ hq hq1 hH hT hρ hE
  exact canonical_raw_to_affine_uniform μ ν r mr ir hr h1 hν y₀ n h ρ hq hq1 hH hR hqR hK
    hp ENNReal.ofReal_ne_top (pe ▸ hS1) (pe ▸ hS2) hRN hT hρ hE hρB hcost

-- Assemble the reverse kernel with the genuine subcritical second moment.
set_option maxHeartbeats 700000 in
theorem original_regular_stationary_padding {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0≤r y)
    (h1 : (∫ y, r y ∂μ)=1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y))=ν)
    (y₀ : Y) (n : ℝ → ℕ) (h : ℝ → ℝ) {q H τ : ℝ}
    (hq : 0<q) (hq1 : q<1) (hH : 0≤H)
    (hi₂ : Integrable (fun y => (q*r y)^2) μ) (hm₂ : (∫ y, (q*r y)^2 ∂μ)<1)
    (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a∈Icc 0 H)
    (hT : Tendsto (fun a => (n a:ℝ)*a^2) (𝓝[>] (0:ℝ)) (𝓝 τ)) :
    uniformStationaryPadding μ ν r q n h := by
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
  apply raw_stationary_padding_limit μ ν r mr hr ir h1 y₀ n h ρ hq hq1 hH hT hρ hE
  apply canonical_raw_to_affine_uniform μ ν r mr ir hr h1 hν y₀ n h ρ hq hq1 hH hR hqR hC
    (p := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hRN) hT hρ hE hb
  exact hcost
end RarePhysicalFamilyApprox
