module

public import ExcursionLogWindows

@[expose] public section

open MeasureTheory ProbabilityTheory
namespace ExcursionLogWindows
open ExcursionNonlinearStationary

theorem expected_reverse_block {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (t : ℝ) (m r : ℕ) :
    (∫ ω, logStatistic t m (block A m r 0 ω) ∂μ) =
      ∫ ω, Real.log (1+pull t m (fun i => A i ω)) ∂μ := by
  let B : Ω → (Fin m → ℝ) := fun ω i => A (blockAddress m r 0 (Fin.rev i)) ω
  let C : Ω → (Fin m → ℝ) := fun ω i => A i ω
  have hB : Measurable B := Measurable.of_eval (fun i => hA _)
  have hC : Measurable C := Measurable.of_eval (fun i => hA _)
  have inj : Function.Injective (fun i : Fin m => blockAddress m r 0 (Fin.rev i)) :=
    (block_injective m r 0).comp Fin.rev_injective
  have hmap : μ.map B = μ.map C := by
    unfold B C
    rw [iIndepFun.map_fun_eq_pi_map (fun i => (hA (blockAddress m r 0 (Fin.rev i))).aemeasurable)
      (hi.precomp inj), iIndepFun.map_fun_eq_pi_map (fun i : Fin m => (hA i).aemeasurable)
      (hi.precomp Fin.val_injective)]
    simp only [hd]
  let P (v : Fin m → ℝ) : ℝ := Real.log (1+pull t m (fun i => if h : i<m then v ⟨i,h⟩ else 0))
  have hP : Measurable P := by
    apply Real.measurable_log.comp
    refine measurable_const.add (pull_measurable _ _ (fun i => ?_) _)
    by_cases h : i<m
    · simpa only [dite_eq_left h] using (measurable_pi_apply (⟨i,h⟩ : Fin m))
    · simpa only [dite_eq_right h] using (measurable_const : Measurable (fun _ : Fin m → ℝ => (0:ℝ)))
  have hrev (ω) : logStatistic t m (block A m r 0 ω) = P (B ω) := rfl
  have hforward (ω) : Real.log (1+pull t m (fun i => A i ω)) = P (C ω) := by
    dsimp [P,C]
    congr 2
    apply pull_congr
    intro i hi'
    simp [hi']
  simp_rw [hrev,hforward]
  rw [← integral_map hB.aemeasurable hP.aestronglyMeasurable, hmap,
    integral_map hC.aemeasurable hP.aestronglyMeasurable]

end ExcursionLogWindows
