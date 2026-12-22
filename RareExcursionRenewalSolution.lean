module

public import RareExcursionStatements
public import ExcursionRenewalExample
public import ExcursionRenewalLaw
public import ExcursionActualRational

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.Operator ENNReal NNReal Classical

namespace RareExcursionRenewalPublished
open RareExcursionRenewalSpec
open RareExcursionMatrixSpec (growth moments polynomial)

private theorem product_eq (s : ℝ) (A : ℕ → ℝ) (n : ℕ) :
    RareExcursionMatrixSpec.product s A n = ExcursionMatrixPath.product s A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change RareExcursionMatrixSpec.transfer s (A n) * RareExcursionMatrixSpec.product s A n =
      (ExcursionMatrixPath.transfer s (A n)) * ExcursionMatrixPath.product s A n
    rw [ih]
    rfl

private theorem growth_eq (s : ℝ) (A : ℕ → ℝ) (n : ℕ) :
    RareExcursionMatrixSpec.growth s A n = ExcursionTerminalCorrection.growth s A n := by
  unfold RareExcursionMatrixSpec.growth ExcursionTerminalCorrection.growth
  rw [product_eq]

private theorem mass_eq (k : ℕ) : tailMass k = ExcursionHavret.D (k:ℝ) := rfl

private theorem weight_eq (k : ℕ) : tailWeight k = ExcursionHavret.weight (k:ℝ) := by
  unfold tailWeight ExcursionHavret.weight
  rw [mass_eq, Real.rpow_natCast]

private theorem law_eq (k : ℕ) : exampleLaw k = ExcursionHavret.law (k:ℝ) := by
  unfold exampleLaw ExcursionHavret.law
  rw [mass_eq, weight_eq]
  rfl

private theorem root_of {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : ℕ → Ω → ℝ} {n : ℕ}
    (h : Multipliers μ A (n+1)) : ExcursionRenewalLinear.Root μ A ((n+1:ℕ):ℝ) :=
  ⟨h.measurable, h.nonneg, h.indep, h.same, h.nontrivial, by positivity,
    by simpa only [Real.rpow_natCast] using h.integrable,
    by simpa only [Real.rpow_natCast] using h.root⟩

universe u
theorem renewal_law : RenewalLawStatement.{u} := by
  intro n
  refine ⟨ExcursionActualRational.regularExpr n,
    fun j _ => ExcursionActualRational.regularExpr_rational n (j+1), ?_⟩
  intro Ω _ μ _ A hA hpos hind hiid hnot hInt hroot
  have hk : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hI : Integrable (fun x => (A 0 x)^((n+1:ℕ):ℝ)) μ := by
    simpa only [Real.rpow_natCast] using hInt
  have hr : (∫ x, (A 0 x)^((n+1:ℕ):ℝ) ∂μ) = 1 := by simpa only [Real.rpow_natCast] using hroot
  have h : ExcursionRenewalLinear.Root μ A ((n+1:ℕ):ℝ) := ⟨hA,hpos,hind,hiid,hnot,hk,hI,hr⟩
  have hk1 : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
  obtain ⟨hg,hD1,⟨C,hC⟩,hU⟩ := ExcursionRenewalLaw.integer_root_law h
  have hrat := ExcursionActualRational.actual_regular_rational μ (A 0) (hA 0) (hpos 0) hnot hk hI hr
    n (by push_cast; linarith)
  have hincfun : (fun x => (1+excursion A x)^(n+1) - (excursion A x)^(n+1)) =
      fun x => ExcursionIncrement.inc ((n+1:ℕ):ℝ) (ExcursionPerpetuityAtRoot.perpetuity A x - 1) := by
    funext x
    unfold ExcursionIncrement.inc
    simp only [Real.rpow_natCast]
    rfl
  have hinc : increment μ A (n+1) = ExcursionRenewalLinear.delta μ A ((n+1:ℕ):ℝ) := by
    unfold increment ExcursionRenewalLinear.delta
    rw [hincfun]
  have hvis (t : ℝ) (j : ℕ) : visit μ A (n+1) t j =
      ∫ x, ExcursionRenewalLinear.visit A ((n+1:ℕ):ℝ) t j x ∂μ := by
    unfold visit ExcursionRenewalLinear.visit
    simp only [Real.rpow_natCast]
    rfl
  have hren : renewal μ A (n+1) = ExcursionRenewalLinear.visits μ A ((n+1:ℕ):ℝ) := by
    funext t
    exact tsum_congr (hvis t)
  have hp (t : ℝ) : (∑ j ∈ Finset.range n,
      ExcursionTaylorBridge.jet (ExcursionPhysicalCorrector.B μ (A 0) n) (j+1)*t^(j+1)) =
      polynomial n (ExcursionActualRational.regularExpr n) (moments μ (A 0)) t := by
    unfold polynomial
    apply Finset.sum_congr rfl
    intro j hj
    rw [(hrat j (Finset.mem_range.mp hj)).2.2]
    rfl
  have hmain : ∀ᶠ t in 𝓝[>] (0:ℝ),
      |ExcursionPhysicalLambda.stationaryRate μ A t -
        polynomial n (ExcursionActualRational.regularExpr n) (moments μ (A 0)) t -
        (-1:ℝ)^n * ((increment μ A (n+1))^2 / (n+1:ℕ)) * t^(n+1) * renewal μ A (n+1) t| ≤
          C * t^(n+1) := by
    filter_upwards [hC] with t ht
    rw [hp t, Real.rpow_natCast, ← hinc, ← hren, ← mul_assoc] at ht
    exact ht
  have hren' : Tendsto (renewal μ A (n+1)) (𝓝[>] 0) atTop := hren ▸ hU
  refine ⟨ExcursionPhysicalLambda.stationaryRate μ A, ?_, fun j hj => (hrat j hj).2.1, ?_, ?_, ?_,
    ⟨C,hmain⟩, hren', ?_⟩
  · intro t ht
    simpa only [growth_eq] using hg t ht
  · rw [hincfun]
    exact h.inc_integrable hk1
  · rw [hinc]; exact hD1
  · intro t ht
    obtain ⟨_,_,hs⟩ := h.linear_estimate hk1
    rw [funext (hvis t)]
    exact (hs t ht).1
  · have hD : 1 ≤ increment μ A (n+1) := by rw [hinc]; exact hD1
    let c := (increment μ A (n+1))^2 / ((n+1:ℕ):ℝ)
    have hc : 0 < c := by dsimp only [c]; positivity
    have hlow : Tendsto (fun t => c * renewal μ A (n+1) t + (-C)) (𝓝[>] 0) atTop :=
      tendsto_atTop_add_const_right _ _ (hren'.const_mul_atTop hc)
    refine tendsto_atTop_mono' _ ?_ hlow
    filter_upwards [hmain, self_mem_nhdsWithin] with t ht ht0
    have htk : 0 < t^(n+1) := pow_pos ht0 _
    rw [le_div_iff₀ htk]
    let r := ExcursionPhysicalLambda.stationaryRate μ A t -
      polynomial n (ExcursionActualRational.regularExpr n) (moments μ (A 0)) t
    let V := renewal μ A (n+1) t
    have hs : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
    have he : (-1:ℝ)^n * r = c*V*t^(n+1) + (-1:ℝ)^n * (r - (-1:ℝ)^n * c * t^(n+1) * V) := by
      linear_combination (c*V*t^(n+1)) * hs
    have ha : |(-1:ℝ)^n * (r - (-1:ℝ)^n * c * t^(n+1) * V)| ≤ C * t^(n+1) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact ht
    change (c*V + (-C)) * t^(n+1) ≤ (-1:ℝ)^n * r
    rw [he]
    have := (abs_le.mp ha).1
    linarith

theorem renewal_size : RenewalSizeStatement.{u} := by
  intro n
  refine ⟨ExcursionActualRational.regularExpr n,
    fun j _ => ExcursionActualRational.regularExpr_rational n (j+1), ?_⟩
  intro Ω _ μ _ A hM
  have h := root_of hM
  have hk1 : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
  obtain ⟨hg,hD1,-,-⟩ := ExcursionRenewalLaw.integer_root_law h
  have hrat := ExcursionActualRational.actual_regular_rational μ (A 0) (hM.measurable 0) (hM.nonneg 0)
    hM.nontrivial h.pos h.int h.root n (by push_cast; linarith)
  have hincfun : (fun x => (1+excursion A x)^(n+1) - (excursion A x)^(n+1)) =
      fun x => ExcursionIncrement.inc ((n+1:ℕ):ℝ) (ExcursionPerpetuityAtRoot.perpetuity A x - 1) := by
    funext x
    unfold ExcursionIncrement.inc
    simp only [Real.rpow_natCast]
    rfl
  have hinc : increment μ A (n+1) = ExcursionRenewalLinear.delta μ A ((n+1:ℕ):ℝ) := by
    unfold increment ExcursionRenewalLinear.delta
    rw [hincfun]
  have hlog : logTilt A (n+1) = ExcursionRenewalLinear.tiltLog A ((n+1:ℕ):ℝ) := by
    funext x
    unfold logTilt ExcursionRenewalLinear.tiltLog
    rw [Real.rpow_natCast]
  have hp (t : ℝ) : (∑ j ∈ Finset.range n,
      ExcursionTaylorBridge.jet (ExcursionPhysicalCorrector.B μ (A 0) n) (j+1)*t^(j+1)) =
      polynomial n (ExcursionActualRational.regularExpr n) (moments μ (A 0)) t := by
    unfold polynomial
    apply Finset.sum_congr rfl
    intro j hj
    rw [(hrat j (Finset.mem_range.mp hj)).2.2]
    rfl
  refine ⟨ExcursionPhysicalLambda.stationaryRate μ A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simpa only [growth_eq] using hg t ht
  · rw [hincfun]
    exact h.inc_integrable hk1
  · rw [hinc]; exact hD1
  · rw [hlog]
    exact (ExcursionHeadlineConstants.actual_tilted_mean μ A (hM.measurable 0) (hM.nonneg 0)
      hM.nontrivial h.pos h.int h.root).1
  · have := ExcursionRenewalLaw.integer_root_coefficient h
    simp only [hp, Real.rpow_natCast] at this
    rw [hlog, hinc]
    exact this
  · intro hd0
    have hd (i : ℕ) : Measure.map (A i) μ = ExcursionHavret.law ((n+1:ℕ):ℝ) :=
      (hM.same i).trans (hd0.trans (law_eq (n+1)))
    refine ⟨?_, ?_, ?_⟩
    · intro hi
      apply ExcursionHavret.law_root_log_not_integrable h.pos
      have hf : Measurable (fun x : ℝ => x^((n+1:ℕ):ℝ) * Real.log x) :=
        (Real.continuous_rpow_const h.pos.le).measurable.mul Real.measurable_log
      rw [← hd 0, integrable_map_measure hf.aestronglyMeasurable (hM.measurable 0).aemeasurable]
      rw [hlog] at hi
      exact hi
    · rw [weight_eq, mass_eq]
      exact div_pos (ExcursionHavret.weight_mem h.pos).1 (ExcursionHavret.tail_mass_pos h.pos)
    · have := ExcursionRenewalExample.example_loglog n hM.measurable hM.nonneg hM.indep hd
      simp only [hp, Real.rpow_natCast] at this
      rw [hinc, weight_eq, mass_eq]
      convert this using 2
      rw [div_eq_mul_inv, mul_inv]
      ring

theorem example_law_exists : ExampleLawExistsStatement := by
  intro n
  have hk : 0 < ((n+1:ℕ):ℝ) := by positivity
  let _ := ExcursionHavret.law_probability hk
  have hp : IsProbabilityMeasure (ExcursionHavret.probability ((n+1:ℕ):ℝ)) := by
    unfold ExcursionHavret.probability; infer_instance
  have hi : iIndepFun ExcursionHavret.multiplier (ExcursionHavret.probability ((n+1:ℕ):ℝ)) :=
    iIndepFun_infinitePi (X := fun _ => fun x : ℝ => max x 0)
      (fun _ => measurable_id.max measurable_const)
  have h := ExcursionRenewalExample.root_of_law hk ExcursionHavret.multiplier_measurable
    (fun _ _ => le_max_right _ _) hi (ExcursionHavret.multiplier_map hk)
  exact ⟨ExcursionHavret.probability ((n+1:ℕ):ℝ), ExcursionHavret.multiplier, hp,
    ⟨h.meas, h.nonneg, h.indep, h.same, h.nontrivial,
      by simpa only [Real.rpow_natCast] using h.int, by simpa only [Real.rpow_natCast] using h.root⟩,
    (ExcursionHavret.multiplier_map hk 0).trans (law_eq (n+1)).symm⟩

end RareExcursionRenewalPublished
