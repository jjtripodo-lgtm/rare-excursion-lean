module

public import ExcursionNF
public import ExcursionProdMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace ExcursionNF
open ExcursionManuscriptCoupling ExcursionNonlinearStationary

/-- The quantitative n-fresh coupling on the original independent-word product,
with the actual subcritical contraction factor. -/
theorem actual_nfresh_gap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {κ p : ℝ} (hk : 0 < κ) (hp : κ/2 < p) (hpk : p < κ)
    (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c)) :
    let m := ∫ x, (A 0 x)^p ∂μ
    0 ≤ m ∧ m < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ n : ℕ,
      Integrable (fun z : Ω × Ω => |V A t n z-W A t n z|^p) (μ.prod μ) ∧
      (∫⁻ z : Ω × Ω, ENNReal.ofReal (|V A t n z-W A t n z|^p) ∂μ.prod μ) ≤
        ENNReal.ofReal ((C*m^n)*t^κ) := by
  dsimp only
  have hp0 : 0 < p := by linarith
  obtain ⟨iA,hm⟩ := ExcursionStrictMoment.subroot (A 0) (hA 0) (ha 0) hnot hp0 hpk hki hroot
  let m := ∫ x, (A 0 x)^p ∂μ
  have hm0 : 0 ≤ m := integral_nonneg (fun x => Real.rpow_nonneg (ha 0 x) _)
  obtain ⟨D,hD⟩ := manuscript_lemma_one μ A hA ha hi hd hnot hk hp hpk hki hroot hna
  refine ⟨hm0,hm,max D 0,le_max_right _ _,?_⟩
  intro t ht n
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  obtain ⟨mX,hX,hSc⟩ := actual_scalar_inputs μ A hA ha hi hd hnot hk hp0 hpk hki hroot
  obtain ⟨hY,iU⟩ := hSc t ht'
  let g : Ω → ℝ := fun x => (RareExcursionComposition.prod (fun j => A j x) n)^p
  let d : Ω → ℝ := fun x => |stationaryY A t x-t*tailX A x|^p
  obtain ⟨ig,eg⟩ := prod_integral_moment μ A hA ha hi hd hp0 iA n
  have mY : Measurable (stationaryY A t) := limit_measurable ht' _ (fun i => hA (i+1)) (fun i x => ha (i+1) x)
  have mTX : Measurable (fun x => t*tailX A x) := measurable_const.mul mX
  have md : Measurable d := (continuous_abs.measurable.comp (mY.sub mTX)).pow_const p
  have id' : Integrable d μ := by
    apply iU.mono' md.aestronglyMeasurable
    filter_upwards [hX,hY] with x hx hy
    change ‖|stationaryY A t x-t*tailX A x|^p‖ ≤ (t*tailX A x)^p
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonpos (sub_nonpos.mpr hy)]
    apply Real.rpow_le_rpow (by linarith) _ hp0.le
    have hY0 : 0 ≤ stationaryY A t x := limit_nonneg ht' _ (fun i => ha (i+1) x)
    linarith
  let L : Ω × Ω → ℝ := fun z => |V A t n z-W A t n z|^p
  have mL : Measurable L := (continuous_abs.measurable.comp
    ((measurable_V A hA ha ht' n).sub (measurable_W A hA t n))).pow_const p
  have hL0 : ∀ z, 0 ≤ L z := fun z => Real.rpow_nonneg (abs_nonneg _) p
  have h_ae : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ tailX A z.2 :=
    (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hX
  have hL : ∀ᵐ z : Ω × Ω ∂μ.prod μ, L z ≤ g z.1*d z.2 := by
    filter_upwards [h_ae] with z hz
    have hb := ExcursionCoupling.forced_synchronous (fun i => ha i z.1) ht.1.le ht.2
      (show 0 ≤ stationaryY A t z.2 from limit_nonneg ht' _ (fun i => ha (i+1) z.2))
      (mul_nonneg ht.1.le hz) n
    have hq := RareExcursionComposition.prod_nonneg (fun j => A j z.1) (fun j => ha j z.1) n
    unfold g d L
    rw [← Real.mul_rpow hq (abs_nonneg _)]
    exact Real.rpow_le_rpow (abs_nonneg _) hb hp0.le
  have hI := ig.mul_prod id'
  have iL : Integrable L (μ.prod μ) := by
    apply hI.mono' mL.aestronglyMeasurable
    filter_upwards [hL] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (hL0 z)]
    exact hz
  refine ⟨iL,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal iL (.of_forall hL0)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ z : Ω × Ω, g z.1*d z.2 ∂μ.prod μ := integral_mono_of_nonneg
      (.of_forall hL0) hI hL
    _ = m^n * ∫ x, d x ∂μ := by rw [integral_prod_mul,eg]
    _ ≤ m^n * (max D 0*t^κ) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hm0 _)
      exact (hD t ht).trans (mul_le_mul_of_nonneg_right (le_max_left D 0) (Real.rpow_nonneg ht.1.le _))
    _ = _ := by ring

end ExcursionNF
