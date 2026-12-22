module

public import RareRegularActualDeletion

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace RareRegularActualDeletion
open ExcursionPerpetuityAtRoot RareRawStationaryBlock
variable {Ω : Type*} [MeasurableSpace Ω]

theorem regular_variance_closed
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (mA : ∀ n, Measurable (A n)) (hA : ∀ n w, 0≤A n w)
    (hD : ∀ n, Measure.map (A n) μ=Measure.map (A 0) μ) (hi : iIndepFun A μ)
    {q r : ℝ} (hq0 : 0<q) (hq1 : q<1) (hr1 : r<1)
    (hI : Integrable (A 0) μ) (hI₂ : Integrable (fun w => (A 0 w)^2) μ)
    (hq : (∫ w, A 0 w ∂μ)=q) (hr : (∫ w, (A 0 w)^2 ∂μ)=r) :
    let c := (1-q)/q
    let Z0 := fun w => Z c 0 (fun j => A j w)
    (∫ w, (Z0 w-1)^2 ∂μ)=(r-q^2)/(q^2*(1-r)) := by
  dsimp only
  let c := (1-q)/q
  let X (w : Ω) := perpetuity A w-1
  let Y (w : Ω) := perpetuity (fun j => A (j+1)) w-1
  let S (w : Ω) := ∑' n, ∏ i ∈ Finset.range (n+1), A (i+1) w
  obtain ⟨hSI,hSI₂,hS₁,hS₂⟩ := RareAffineSecondMoment.iid_affine_first_second μ A
    mA hA hi hD hI hI₂ hq hr hq1 hr1
  obtain ⟨hp,hRec,hMap⟩ := RareAffineSecondMoment.affine_joint_of_first_moment μ A
    mA hA hi hD hI (hq ▸ hq1)
  have hYS : Y =ᵐ[μ] S := by
    filter_upwards [hp] with w hw
    let P (n : ℕ) := ∏ i ∈ Finset.range n, A (i+1) w
    have hPx : HasSum P (perpetuity (fun j => A (j+1)) w) :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun n => Finset.prod_nonneg (fun i _ => hA (i+1) w)) _).2 hw
    have h := hPx.summable.sum_add_tsum_nat_add 1
    change (∑ i ∈ Finset.range 1, P i) + (∑' n, P (n+1)) = perpetuity (fun j => A (j+1)) w at h
    simp only [Finset.sum_range_one,P,Finset.prod_range_zero] at h
    dsimp only [Y,S]
    linarith
  have mX : Measurable (perpetuity A) :=
    ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval mA)
  have mY : Measurable (perpetuity (fun i => A (i+1))) :=
    ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval (fun i => mA (i+1)))
  have law : ∀ f : ℝ → ℝ, Measurable f → (∫ w, f (X w) ∂μ)=(∫ w, f (Y w) ∂μ) := by
    intro f mf
    let F (x : ℝ) := f (x-1)
    have mm : Measurable F := mf.comp (measurable_id.sub_const _)
    change (∫ w, F (perpetuity A w) ∂μ)=(∫ w, F (perpetuity (fun j => A (j+1)) w) ∂μ)
    rw [← integral_map mX.aemeasurable mm.aestronglyMeasurable,
      hMap,integral_map mY.aemeasurable mm.aestronglyMeasurable]
  have mapInt (f : ℝ → ℝ) (mf : Measurable f) (hYI : Integrable (fun w => f (Y w)) μ) :
      Integrable (fun w => f (X w)) μ := by
    let F (x : ℝ) := f (x-1)
    have mm : Measurable F := mf.comp (measurable_id.sub_const _)
    apply (integrable_map_measure mm.aestronglyMeasurable mX.aemeasurable).1
    rw [hMap]
    exact (integrable_map_measure mm.aestronglyMeasurable mY.aemeasurable).2 hYI
  have hIX : Integrable X μ := mapInt id measurable_id (hSI.congr hYS.symm)
  have hYS₂ : (fun w => Y w^2) =ᵐ[μ] (fun w => S w^2) := hYS.mono fun w hw => congrArg (fun x : ℝ => x^2) hw
  have hIX₂ := mapInt (fun x => x^2) (measurable_id.pow_const 2) (hSI₂.congr hYS₂.symm)
  have hEX : (∫ w, X w ∂μ)=q/(1-q) := (law id measurable_id).trans
    ((integral_congr_ae hYS).trans hS₁)
  have hEX₂ : (∫ w, (X w)^2 ∂μ)=r*(1+q)/((1-q)*(1-r)) :=
    (law (fun x => x^2) (measurable_id.pow_const 2)).trans ((integral_congr_ae hYS₂).trans hS₂)
  have heq (w : Ω) : Z c 0 (fun j => A j w) = c*X w := by simp [Z,X,perpetuity]
  rw [integral_congr_ae (ae_of_all _ fun w => show (Z c 0 (fun j => A j w)-1)^2 = c^2*(X w)^2-2*c*X w+1 by rw [heq]; ring)]
  have hf1 : Integrable (fun w => c^2*(X w)^2-2*c*X w) μ :=
    (hIX₂.const_mul (c^2)).sub (hIX.const_mul (2*c))
  rw [integral_add hf1 (integrable_const 1),
    integral_sub (hIX₂.const_mul (c^2)) (hIX.const_mul (2*c)),integral_const_mul,integral_const_mul,
    hEX₂,hEX]
  simp only [integral_const,probReal_univ,one_smul]
  dsimp only [c]
  field_simp [hq0.ne',(sub_pos.mpr hq1).ne',(sub_pos.mpr hr1).ne']
  ring

end RareRegularActualDeletion
end
