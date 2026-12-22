module

public import ExcursionPhysicalCorrector
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
namespace ExcursionAnalyticB
open ExcursionTaylorBridge

theorem physical_B_formula {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) (n : ℕ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ) (t : ℝ) :
    ExcursionPhysicalCorrector.B μ A n t = -signedB n (moments μ A) (-t) := by
  have h := signedB_is_physical μ A n (-t) hA
  rw [neg_neg, orig_center_eq_mean] at h
  change signedB n (moments μ A) (-t) = -ExcursionPhysicalCorrector.B μ A n t at h
  linarith

theorem physical_B_analytic {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) (n : ℕ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) :
    AnalyticAt ℝ (ExcursionPhysicalCorrector.B μ A n) 0 := by
  let m := moments μ A
  have hB : AnalyticAt ℝ (signedB n m) (0:ℝ) := by
    unfold signedB
    refine Finset.analyticAt_fun_sum _ (fun j _ => ?_)
    let c : ℝ → ℝ := fun _ => m j.val
    let q : ℝ → ℝ := fun s => analyticCandidate n m s j
    have hq : AnalyticAt ℝ q 0 := corrector_analytic n m hm j
    have hc : AnalyticAt ℝ c 0 := analyticAt_const
    have hp := (analyticAt_id (𝕜 := ℝ) (z := (0:ℝ))).pow (j.val+1)
    exact hc.mul (hp.mul hq)
  have hneg : AnalyticAt ℝ (fun t : ℝ => -t) 0 := analyticAt_id.neg
  have hh : AnalyticAt ℝ (signedB n m) ((fun t : ℝ => -t) 0) := by
    simpa only [neg_zero] using hB
  have he : ExcursionPhysicalCorrector.B μ A n = fun t => -signedB n m (-t) :=
    funext (physical_B_formula μ A n hA)
  rw [he]
  exact (hh.comp hneg).neg

noncomputable def P (f : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), jet f j * t^j

theorem analytic_taylor_remainder {f : ℝ → ℝ} (ha : AnalyticAt ℝ f 0) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[≥] 0, |f t-P f n t| ≤ C*t^(n+1) := by
  have hc : ContDiffAt ℝ ((n:WithTop ℕ∞)+1) f 0 := ha.contDiffAt
  obtain ⟨u,hu,hU⟩ := hc.contDiffOn le_rfl (by simp)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hu
  let δ : ℝ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsub : Icc (0:ℝ) δ ⊆ u := by
    intro t ht
    apply he
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt (by dsimp [δ]; linarith)
  have hC' : ContDiffOn ℝ ((n:WithTop ℕ∞)+1) f (Icc (0:ℝ) δ) := hU.mono hsub
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound hC'
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) δ := ⟨le_rfl,hδ.le⟩
  have hud : UniqueDiffOn ℝ (Icc (0:ℝ) δ) := uniqueDiffOn_Icc hδ
  have hp (t : ℝ) : taylorWithinEval f n (Icc (0:ℝ) δ) 0 t = P f n t := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro j hj
    rw [iteratedDerivWithin_eq_iteratedDeriv hud ha.contDiffAt h0]
    unfold jet
    rw [sub_zero,smul_eq_mul,div_eq_mul_inv]
    ring
  refine ⟨max 0 C,le_max_left _ _, ?_⟩
  have hb : ∀ᶠ t : ℝ in 𝓝[≥] 0, t < δ := (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [hb,self_mem_nhdsWithin] with t ht htn
  have hx := hC t ⟨htn,ht.le⟩
  rw [hp, Real.norm_eq_abs, sub_zero] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg htn _))

theorem actual_B_regular_remainder {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) (n : ℕ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[≥] 0,
      |ExcursionPhysicalCorrector.B μ A n t - P (ExcursionPhysicalCorrector.B μ A n) n t| ≤ C*t^(n+1) :=
  analytic_taylor_remainder (physical_B_analytic μ A n hA hm) n


theorem physical_B_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) (n : ℕ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ) :
    ExcursionPhysicalCorrector.B μ A n 0 = 0 := by
  rw [physical_B_formula μ A n hA]
  simp [signedB, pow_succ]

theorem physical_P_positive_degrees {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) (n : ℕ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ) (t : ℝ) :
    P (ExcursionPhysicalCorrector.B μ A n) n t =
      ∑ j ∈ Finset.range n, jet (ExcursionPhysicalCorrector.B μ A n) (j+1)*t^(j+1) := by
  unfold P
  rw [Finset.sum_range_succ']
  simp [jet, physical_B_zero μ A n hA]

end ExcursionAnalyticB
