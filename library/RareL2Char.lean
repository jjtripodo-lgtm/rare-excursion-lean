module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators RealInnerProductSpace
namespace RareL2Char

abbrev Grid (k : ℕ) := EuclideanSpace ℝ (Fin k)

theorem Lp_real_shift_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (u : ℕ → Lp ℝ 2 μ) (v : Lp ℝ 2 μ) (d : ℕ → ℝ) (c : ℝ)
    (hu : Tendsto u atTop (𝓝 v)) (hd : Tendsto d atTop (𝓝 c)) :
    TendstoInMeasure μ (fun n w => u n w + d n) atTop (fun w => v w + c) := by
  let one : Lp ℝ 2 μ := (memLp_const (1:ℝ)).toLp (fun _ => 1)
  have ho : (one : Ω → ℝ) =ᵐ[μ] fun _ => 1 := MemLp.coeFn_toLp _
  have hL : Tendsto (fun n => u n + d n • one) atTop (𝓝 (v+c • one)) :=
    hu.add (hd.smul tendsto_const_nhds)
  apply (tendstoInMeasure_of_tendsto_Lp hL).congr_left _ |>.congr_right ?_
  · filter_upwards [Lp.coeFn_add v (c • one),Lp.coeFn_smul c one,ho] with w h1 h2 h3
    simpa [h2,h3] using h1
  · intro n
    filter_upwards [Lp.coeFn_add (u n) (d n • one), Lp.coeFn_smul (d n) one,ho] with w h1 h2 h3
    simpa [h2,h3] using h1

theorem grid_char_eq_projection {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {k : ℕ} (F : Ω → Grid k) (mF : AEMeasurable F μ) (t : Grid k) :
    charFun (μ.map F) t = charFun (μ.map (fun w => inner ℝ (F w) t)) 1 := by
  have mh : AEMeasurable (fun w => inner ℝ (F w) t) μ :=
    (continuous_id.inner continuous_const).measurable.comp_aemeasurable mF
  rw [charFun_apply,charFun_apply_real,integral_map mF,integral_map mh]
  · simp
  all_goals fun_prop

theorem finite_grid_L2_characteristic {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ}
    (u : ℕ → Fin k → Lp ℝ 2 μ) (v : Fin k → Lp ℝ 2 μ)
    (d : ℕ → Fin k → ℝ) (c : Fin k → ℝ)
    (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i)))
    (hd : ∀ i, Tendsto (fun n => d n i) atTop (𝓝 (c i))) (t : Grid k) :
    Tendsto (fun n => charFun (μ.map (fun w =>
      WithLp.toLp 2 (fun i => u n i w + d n i))) t) atTop
      (𝓝 (charFun (μ.map (fun w => WithLp.toLp 2 (fun i => v i w+c i))) t)) := by
  let F (n : ℕ) (w : Ω) : Grid k := WithLp.toLp 2 (fun i => u n i w + d n i)
  let G (w : Ω) : Grid k := WithLp.toLp 2 (fun i => v i w + c i)
  have mF (n) : AEMeasurable (F n) μ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i => (Lp.aestronglyMeasurable (u n i)).aemeasurable.add aemeasurable_const)
  have mG : AEMeasurable G μ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i => (Lp.aestronglyMeasurable (v i)).aemeasurable.add aemeasurable_const)
  let W (n : ℕ) : Lp ℝ 2 μ := ∑ i, (t.ofLp i) • u n i
  let Y : Lp ℝ 2 μ := ∑ i, (t.ofLp i) • v i
  let D (n : ℕ) : ℝ := ∑ i, (t.ofLp i)*d n i
  let C : ℝ := ∑ i, (t.ofLp i)*c i
  have hW : Tendsto W atTop (𝓝 Y) :=
    tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.smul (hu i))
  have hD : Tendsto D atTop (𝓝 C) :=
    tendsto_finsetSum _ (fun i _ => (hd i).const_mul _)
  have we (n : ℕ) : (W n : Ω → ℝ) =ᵐ[μ] fun w => ∑ i, t.ofLp i * u n i w := by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    have h : ∀ᵐ w ∂μ, ∀ i, (t.ofLp i • u n i) w = t.ofLp i * u n i w :=
      Filter.eventually_all.mpr fun i => Lp.coeFn_smul (t.ofLp i) (u n i)
    exact h.mono fun w hw => Finset.sum_congr rfl fun i _ => hw i
  have ye : (Y : Ω → ℝ) =ᵐ[μ] fun w => ∑ i, t.ofLp i * v i w := by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    have h : ∀ᵐ w ∂μ, ∀ i, (t.ofLp i • v i) w = t.ofLp i * v i w :=
      Filter.eventually_all.mpr fun i => Lp.coeFn_smul (t.ofLp i) (v i)
    exact h.mono fun w hw => Finset.sum_congr rfl fun i _ => hw i
  have eF (n : ℕ) : (fun w => W n w+D n) =ᵐ[μ] fun w => inner ℝ (F n w) t := by
    filter_upwards [we n] with w hw
    simp only [PiLp.inner_apply,Real.inner_apply]
    change W n w+D n = ∑ i, (u n i w + d n i)*t.ofLp i
    simp_rw [mul_comm (_ + _) (t.ofLp _),mul_add,Finset.sum_add_distrib,hw,D]
  have eG : (fun w => Y w+C) =ᵐ[μ] fun w => inner ℝ (G w) t := by
    filter_upwards [ye] with w hw
    simp only [PiLp.inner_apply,Real.inner_apply]
    change Y w+C = ∑ i, (v i w+c i)*t.ofLp i
    simp_rw [mul_comm (_ + _) (t.ofLp _),mul_add,Finset.sum_add_distrib,hw,C]
  have hl := ((Lp_real_shift_tendsto μ W Y D C hW hD).congr_left eF).congr_right eG
  have hQ := hl.tendstoInDistribution_of_aemeasurable
    (fun n => (continuous_id.inner continuous_const).measurable.comp_aemeasurable (mF n))
    ((continuous_id.inner continuous_const).measurable.comp_aemeasurable mG)
  change Tendsto (fun n => charFun (μ.map (F n)) t) atTop (𝓝 (charFun (μ.map G) t))
  simpa only [grid_char_eq_projection μ _ mG t,
    (fun n => grid_char_eq_projection μ _ (mF n) t)] using hQ.tendsto_charFun (1:ℝ)

end RareL2Char
