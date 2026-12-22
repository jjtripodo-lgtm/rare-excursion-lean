module

public import RareShellPointProcess
public import RarePoissonLikelihoodJoin

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace RareCutoffCompound
noncomputable section

def markTotal (f : ℝ → ℝ) (w : CountMarks ℝ) : ℝ := ∑ i : Fin w.1, f (w.2 i)

def partialLaplace (f : ℝ → ℝ) (n : ℕ) (w : ℕ → CountMarks ℝ) : ℝ :=
  Real.exp (-∑ i ∈ Finset.range n, markTotal f (w i))

def fullLaplace (f : ℝ → ℝ) (w : ℕ → CountMarks ℝ) : ℝ :=
  ⨅ n, partialLaplace f n w

theorem measurable_markTotal (f : ℝ → ℝ) (hf : Measurable f) : Measurable (markTotal f) := by
  unfold markTotal
  simpa only [zero_add] using sum_marks_measurable 0 f hf

theorem measurable_partialLaplace (f : ℝ → ℝ) (hf : Measurable f) (n : ℕ) :
    Measurable (partialLaplace f n) :=
  (Finset.measurable_sum _ (fun i _ =>
    (measurable_markTotal f hf).comp (measurable_pi_apply i))).neg.exp

theorem partialLaplace_bound (f : ℝ → ℝ) (hfn : ∀ x, 0≤f x)
    (n : ℕ) (w : ℕ → CountMarks ℝ) : 0 ≤ partialLaplace f n w ∧ partialLaplace f n w ≤ 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hfn _))⟩

theorem partialLaplace_anti (f : ℝ → ℝ) (hfn : ∀ x, 0≤f x) (w : ℕ → CountMarks ℝ) :
    Antitone (fun n => partialLaplace f n w) := by
  intro a b hab
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => hfn _)

-- Bounded budget for finite independent measurement-factor calculation.
set_option maxHeartbeats 550000 in
theorem shell_partial_laplace {κ R : ℝ} (hk : 0<κ) (hR : 0<R)
    (f : ℝ → ℝ) (hf : Measurable f) (hfn : ∀ x, 0≤f x) (n : ℕ) :
    (∫ w, partialLaplace f (n+1) w ∂fullTape κ R) =
    Real.exp (∫ x, (Real.exp (-f x)-1) ∂levyCut κ R (delta n)) := by
  let P := fullTape κ R
  let F (i : ℕ) (w : ℕ → CountMarks ℝ) := Real.exp (-markTotal f (w i))
  let : ∀ i, IsProbabilityMeasure (shellTape κ R i) := fun i => shellTape_prob hk hR i
  have mg : Measurable (fun w => Real.exp (-markTotal f w)) :=
    (measurable_markTotal f hf).neg.exp
  have mF (i) : Measurable (F i) := mg.comp (measurable_pi_apply i)
  have hI : iIndepFun F P := iIndepFun_infinitePi (X := fun _ w => Real.exp (-markTotal f w))
    (fun _ => mg)
  have hi : iIndepFun (fun i : Fin (n+1) => F i) P := hI.precomp Fin.val_injective
  have e (w : ℕ → CountMarks ℝ) : partialLaplace f (n+1) w = ∏ i : Fin (n+1), F i w := by
    unfold partialLaplace F
    rw [← Real.exp_sum,← Finset.sum_neg_distrib]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun i => -markTotal f (w i)) _).symm
  have e₂ (i : ℕ) : (∫ w, F i w ∂P) = Real.exp (∫ x, (Real.exp (-f x)-1) ∂shellSeq κ R i) := by
    have := shellSeq_finite hk hR.le i
    have mp := measurePreserving_eval_infinitePi (shellTape κ R) i
    change (∫ w, Real.exp (-markTotal f (w i)) ∂Measure.infinitePi (shellTape κ R)) = _
    have hmp := integral_map (μ := Measure.infinitePi (shellTape κ R))
      (φ := fun w : ℕ → CountMarks ℝ => w i)
      mp.measurable.aemeasurable mg.aestronglyMeasurable
    rw [mp.map_eq] at hmp
    rw [← hmp]
    unfold shellTape
    simp_rw [markTotal,← pointMeasure_integral _ _ hf]
    exact pointMeasure_normalized_intensity_laplace _ (shellSeq_nonzero hk hR i) f hf hfn
  simp_rw [e]
  change (∫ w, ∏ i : Fin (n+1), F i w ∂P) = _
  rw [hi.integral_fun_prod_eq_prod_integral (fun i => (mF i).aestronglyMeasurable)]
  simp_rw [e₂]
  have hs := Fin.sum_univ_eq_sum_range
    (fun i => ∫ x, Real.exp (-f x)-1 ∂shellSeq κ R i) (n+1)
  rw [← Real.exp_sum,hs,← integral_finsetSum_measure]
  · rw [shellSeq_sum]
  · intro i _
    have := shellSeq_finite hk hR.le i
    apply Integrable.sub _ (integrable_const 1)
    apply Integrable.of_bound hf.neg.exp.aestronglyMeasurable 1
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
      exact neg_nonpos.mpr (hfn x)

theorem full_shell_laplace {κ R : ℝ} (hk : 0<κ) (hR : 0<R)
    (f : ℝ → ℝ) (hf : Measurable f) (hfn : ∀ x, 0≤f x)
    (hI : Integrable (fun x => Real.exp (-f x)-1) (RarePoissonIntensity.intensity κ R)) :
    (∫ w, fullLaplace f w ∂fullTape κ R) =
      Real.exp (∫ x, (Real.exp (-f x)-1) ∂RarePoissonIntensity.intensity κ R) := by
  let P := fullTape κ R
  let ν := RarePoissonIntensity.intensity κ R
  let : IsProbabilityMeasure P := fullTape_probability hk hR
  have hp (w : ℕ → CountMarks ℝ) :
      Tendsto (fun n => partialLaplace f n w) atTop (𝓝 (fullLaplace f w)) := by
    apply tendsto_atTop_ciInf (partialLaplace_anti f hfn w)
    exact ⟨0,by rintro _ ⟨n,rfl⟩; exact (partialLaplace_bound f hfn n w).1⟩
  have hP := tendsto_integral_filter_of_dominated_convergence (μ := P)
    (fun _ => (1:ℝ)) (Eventually.of_forall fun n => (measurable_partialLaplace f hf n).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (partialLaplace_bound f hfn n w).1]
      exact (partialLaplace_bound f hfn n w).2)
    (integrable_const _) (ae_of_all _ hp)
  have hC : Tendsto (fun δ => ∫ x, (Real.exp (-f x)-1) ∂levyCut κ R δ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, (Real.exp (-f x)-1) ∂ν)) := by
    have hpos : ∀ᵐ x ∂ν, 0 < x := (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (μ := volume) measurableSet_Ioi)
    simp only [levyCut, ← integral_indicator measurableSet_Ioi]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖Real.exp (-f x)-1‖)
      (Eventually.of_forall fun δ => hI.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun δ => ae_of_all _ fun x => ?_) hI.norm ?_
    · by_cases hx : x ∈ Ioi δ
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx,norm_zero]
        exact norm_nonneg _
    · filter_upwards [hpos] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(eventually_lt_nhds hx).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with δ hδ
      exact (indicator_of_mem (show x ∈ Ioi δ from hδ)
        (fun y : ℝ => Real.exp (-f y)-1)).symm
  have A := hP.comp (tendsto_add_atTop_nat 1)
  have C := (Real.continuous_exp.tendsto _).comp (hC.comp delta_tendsto)
  exact tendsto_nhds_unique A (C.congr (fun n => (shell_partial_laplace hk hR f hf hfn n).symm))

end
end RareCutoffCompound
