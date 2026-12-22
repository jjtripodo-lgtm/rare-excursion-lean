module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace RareExponentialLimit

theorem continuous_of_tendstoInMeasure {Ω E F : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure Ω) [IsFiniteMeasure μ] (u : ℕ → Ω → E) (v : Ω → E)
    (c : E → F) (hc : Continuous c)
    (hm : ∀ n, AEStronglyMeasurable (fun x => c (u n x)) μ)
    (h : TendstoInMeasure μ u atTop v) :
    TendstoInMeasure μ (fun n x => c (u n x)) atTop (fun x => c (v x)) := by
  intro ε hε
  apply tendsto_of_subseq_tendsto
  intro a ha
  obtain ⟨b,_,hb⟩ := (h.comp ha).exists_seq_tendsto_ae
  refine ⟨b, ?_⟩
  exact (tendstoInMeasure_of_tendsto_ae (fun n => hm (a (b n)))
    (hb.mono fun x hx => hc.continuousAt.tendsto.comp hx)) ε hε

theorem exp_uniformIntegrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (g : ℕ → Ω → ℝ) (mg : ∀ n, AEStronglyMeasurable (g n) μ)
    (i₁ : ∀ n, Integrable (fun w => Real.exp (g n w)) μ)
    {p B : ℝ} (hp : 1 < p)
    (ip : ∀ n, Integrable (fun w => Real.exp (p*g n w)) μ)
    (Bp : ∀ n, (∫ w, Real.exp (p*g n w) ∂μ) ≤ B) :
    UniformIntegrable (fun n w => Real.exp (g n w)) 1 μ := by
  apply uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun n => Real.continuous_exp.comp_aestronglyMeasurable (mg n))
  intro ε hε
  by_cases htop : ε = ∞
  · exact ⟨0, fun _ => htop ▸ le_top⟩
  have hrε : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  have H : Tendsto (fun T : ℝ => Real.exp (-((p-1)*T))*B) atTop (𝓝 0) := by
    have hT := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (sub_pos.mpr hp)).2 tendsto_id)
    simpa only [zero_mul,Function.comp_apply,id_eq] using hT.mul_const B
  obtain ⟨T,hT⟩ := ((tendsto_order.mp H).2 _ hrε).exists
  let C : ℝ≥0 := ⟨Real.exp T,(Real.exp_pos _).le⟩
  refine ⟨C,?_⟩
  intro n
  let S : Set Ω := {w | C ≤ ‖Real.exp (g n w)‖₊}
  have sM : NullMeasurableSet S μ :=
    nullMeasurableSet_le aemeasurable_const
      (Real.continuous_exp.comp_aestronglyMeasurable (mg n)).nnNorm.aemeasurable
  have hI := (i₁ n).indicator₀ sM
  rw [show eLpNorm ({w | C ≤ ‖Real.exp (g n w)‖₊}.indicator
      (fun w => Real.exp (g n w))) 1 μ = ENNReal.ofReal
      (∫ w, ‖S.indicator (fun w => Real.exp (g n w)) w‖ ∂μ) by
    rw [ofReal_integral_norm_eq_lintegral_eNorm hI,
      eLpNorm_one_eq_lintegral_eNorm hI.aestronglyMeasurable]]
  rw [← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ w, Real.exp (-((p-1)*T)) * Real.exp (p*g n w) ∂μ := by
      apply integral_mono hI.norm ((ip n).const_mul _)
      intro w
      change ‖S.indicator (fun w => Real.exp (g n w)) w‖ ≤ Real.exp (-((p-1)*T)) * Real.exp (p*g n w)
      by_cases hw : w ∈ S
      · have hh : Real.exp T ≤ Real.exp (g n w) := by
          change C ≤ ‖Real.exp (g n w)‖₊ at hw
          exact (show Real.exp T ≤ (‖Real.exp (g n w)‖₊ : ℝ) from hw).trans_eq
            (Real.norm_of_nonneg (Real.exp_pos _).le)
        have hT' := Real.exp_le_exp.mp hh
        rw [indicator_of_mem hw,Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      · rw [indicator_of_notMem hw,norm_zero]
        positivity
    _ ≤ _ := by
      rw [integral_const_mul]
      exact ((mul_le_mul_of_nonneg_left (Bp n) (Real.exp_pos _).le)).trans hT.le

theorem exp_L1_and_mean_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (g : ℕ → Ω → ℝ) (G : Ω → ℝ) (mg : ∀ n, AEStronglyMeasurable (g n) μ)
    (i₁ : ∀ n, Integrable (fun w => Real.exp (g n w)) μ)
    (m₁ : ∀ n, (∫ w, Real.exp (g n w) ∂μ) = 1)
    {p B : ℝ} (hp : 1 < p)
    (ip : ∀ n, Integrable (fun w => Real.exp (p*g n w)) μ)
    (Bp : ∀ n, (∫ w, Real.exp (p*g n w) ∂μ) ≤ B)
    (h : TendstoInMeasure μ g atTop G) :
    Integrable (fun w => Real.exp (G w)) μ ∧
    Tendsto (fun n => ∫ w, |Real.exp (g n w)-Real.exp (G w)| ∂μ) atTop (𝓝 0) ∧
      (∫ w, Real.exp (G w) ∂μ) = 1 := by
  have H := exp_uniformIntegrable μ g mg i₁ hp ip Bp
  have hE := continuous_of_tendstoInMeasure μ g G Real.exp Real.continuous_exp
    (fun n => Real.continuous_exp.comp_aestronglyMeasurable (mg n)) h
  have hG := H.integrable_of_tendstoInMeasure hE
  have hL := tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
    (fun n => (i₁ n).aestronglyMeasurable) (memLp_one_iff_integrable.mpr hG) H.1 hE
  have he (n : ℕ) :
      eLpNorm ((fun w => Real.exp (g n w))-(fun w => Real.exp (G w))) 1 μ =
        ENNReal.ofReal (∫ w, |Real.exp (g n w)-Real.exp (G w)| ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm ((i₁ n).sub hG).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm ((i₁ n).sub hG)]
    simp only [Real.norm_eq_abs,Pi.sub_apply]
  have hL' : Tendsto (fun n => ∫ w, |Real.exp (g n w)-Real.exp (G w)| ∂μ) atTop (𝓝 0) := by
    simp_rw [he] at hL
    have ht := ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ∞) |>.tendsto.comp hL
    refine (show Tendsto _ atTop (𝓝 (0:ℝ)) from ht).congr ?_
    intro n
    exact ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)
  have hi := tendsto_integral_of_L1 (fun w => Real.exp (G w)) hG.aestronglyMeasurable
    (Eventually.of_forall i₁) (by
      convert hL using 1
      funext n
      rw [eLpNorm_one_eq_lintegral_eNorm ((i₁ n).sub hG).aestronglyMeasurable]
      rfl)
  exact ⟨hG,hL',(tendsto_nhds_unique (by simpa only [m₁] using hi)
    (tendsto_const_nhds (x := (1:ℝ))))⟩

end RareExponentialLimit
