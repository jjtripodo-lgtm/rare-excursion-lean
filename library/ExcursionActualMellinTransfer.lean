module

public import ExcursionSignedMobius
public import ExcursionActualResidualProfiles
public import ExcursionProdMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace ExcursionActualMellinTransfer
open ExcursionNF ExcursionResidualDerivative ExcursionTaylorBridge
open ExcursionPhysicalCorrector RareExcursionComposition
noncomputable section

-- Bounded allowance for moment and measure-integral elaboration.
set_option maxHeartbeats 650000 in
/-- Equation (3), translating the checked signed tail kernel to the literal
Mellin integral of the composed residual, for every finite depth. -/
theorem actual_profile_mellin {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (n : ℕ) {κ : ℝ} (hlo : (n:ℝ) < κ) (hhi : κ < (n:ℝ)+1)
    (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hr : (∫ x, (A 0 x)^κ ∂μ) = 1) (d : ℕ) :
    (∫ x, g μ (A 0) n 0 x * profile μ A κ d x) =
      tailConst μ A κ * κ * (∫ y in Ioi (0:ℝ), (∫ a,
        R μ (A 0) n 0 (iter (fun j => A j a) y d) ∂μ)*y^(-1-κ)) := by
  have hk : 0 < κ := (Nat.cast_nonneg n).trans_lt hlo
  have hlower (j : Fin n) := ExcursionStrictMoment.subroot (A 0) (hA 0) (ha 0) hnot
    (p := ((j.val+1:ℕ):ℝ)) (by positivity)
    (lt_of_le_of_lt (by exact_mod_cast j.isLt) hlo) hki hr
  have hI (j : Fin n) : Integrable (fun x => (A 0 x)^(j.val+1)) μ := by
    simpa only [Real.rpow_natCast] using (hlower j).1
  have hm (j : Fin n) : moments μ (A 0) j.val ≠ 1 := by
    apply ne_of_lt
    simpa only [moments,Real.rpow_natCast] using (hlower j).2
  let Q (d : ℕ) (w : Ω) := prod (fun j => A j w) d
  let S (d : ℕ) (w : Ω) := sum (fun j => A j w) d
  have mQ (j : ℕ) : Measurable (Q j) := by
    induction j with
    | zero => exact measurable_const
    | succ j ih => exact (hA j).mul ih
  have mS (j : ℕ) : Measurable (S j) := by
    induction j with
    | zero => exact measurable_const
    | succ j ih => exact ih.add (mQ j)
  let f := R μ (A 0) n 0
  let G := g μ (A 0) n 0
  have hG0 (x : ℝ) (hx : x ≤ 0) : G x = 0 :=
    indicator_of_notMem (show x ∉ Ioi (0:ℝ) from not_lt_of_ge hx) _
  have hf (y : ℝ) (hy : 0 ≤ y) : f y = ∫ x in Iio y, G x := by
    rw [integral_g_eq_residual_sub μ (A 0) n hI hm 0 y hy]
    have hc := Filter.Eventually.self_of_nhds (physical_cancellation μ (A 0) n hI hm)
    change R μ (A 0) n 0 y = R μ (A 0) n 0 y - R μ (A 0) n 0 0
    rw [hc.1,sub_zero]
  obtain ⟨C,hC,hD⟩ := eventual_dom μ (A 0) n hI hm κ
  have domBound := Filter.Eventually.self_of_nhds hD
  have hGint : Integrable (fun x => |G x| * (if 0 < x then x^(-κ) else 0)) := by
    have mP : Measurable (fun x : ℝ => if 0 < x then x^(-κ) else 0) :=
      (measurable_id.pow_const _).ite measurableSet_Ioi measurable_const
    refine (integrable_dom n hlo hhi C).mono'
      ((continuous_abs.measurable.comp (measurable_g μ (A 0) n 0)).mul mP).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    by_cases hx : 0 < x
    · rw [ite_eq_left hx,Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hx.le _))]
      exact domBound x
    · have hz := domBound x
      simpa [ite_eq_right hx,hG0 x (le_of_not_gt hx), G] using hz
  have hT := ExcursionSignedProfile.profile_transport μ (Q d) (S d) (mQ d) (mS d)
    (fun a => prod_nonneg _ (fun j => ha j a) d) (fun a => sum_nonneg _ (fun j => ha j a) d)
    hk (prod_integral_moment μ A hA ha hi hd hk hki d).1 G f
    (measurable_g μ (A 0) n 0) hG0 hf hGint
  let c := tailConst μ A κ
  have hh (x : ℝ) : profile μ A κ d x =
      c * (∫ a, x^(-κ) * (max (Q d a-x*S d a) 0)^κ ∂μ) := by
    unfold profile
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun a => by dsimp [Q,S,c]; ring)
  simp_rw [hh]
  have he : (∫ x, G x * (c * ∫ a, x^(-κ) * (max (Q d a-x*S d a) 0)^κ ∂μ)) =
      c * (∫ x, G x * (∫ a, x^(-κ) * (max (Q d a-x*S d a) 0)^κ ∂μ)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [he,hT,← mul_assoc]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun a => by
    change f (Q d a*y/(1+S d a*y)) = f (iter (fun j => A j a) y d)
    rw [iter_formula _ (fun j => ha j a) (show 0 ≤ y from (show 0 < y from hy).le)]
  )

end
end ExcursionActualMellinTransfer
