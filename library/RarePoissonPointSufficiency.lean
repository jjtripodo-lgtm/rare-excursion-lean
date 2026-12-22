module

public import RarePointLikelihoodFactor
public import RareCountMarksBorel
public import RareObservedSufficiency
public import RareSequenceComparison

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory
namespace RareCutoffCompound
open RareSequenceComparison RareGridComparison

theorem point_factors_infinite {κ R H : ℝ} (hk1 : 1<κ) (hk2 : κ<2) (hR : 0<R)
    (g : ℝ → (ℕ → CountMarks ℝ) → ℝ)
    (ig : ∀ h ∈ Icc 0 H, Integrable (fun w => Real.exp (g h w)) (fullTape κ R))
    (hw : ∀ h ∈ Icc 0 H, Tendsto
        (fun n => ∫ w, |Real.exp (shellCutoff κ R h n w)-Real.exp (g h w)| ∂fullTape κ R)
        atTop (𝓝 0)) :
    ∃ L : ℝ → Measure ℝ → ℝ,
      (∀ h ∈ Icc 0 H, Measurable (L h)) ∧ (∀ h m, 0 ≤ L h m) ∧
      ∀ h ∈ Icc 0 H,
        (fun w => Real.exp (g h w)) =ᵐ[fullTape κ R] (L h ∘ shellPointProcess) := by
  classical
  let μ := fullTape κ R
  have he (h) (hh : h ∈ Icc (0:ℝ) H) :
      ∃ L : Measure ℝ → ℝ, Measurable L ∧ (∀ m, 0≤L m) ∧
        (fun w => Real.exp (g h w)) =ᵐ[μ] (L ∘ shellPointProcess) := by
    let f (n : ℕ) (w : ℕ → CountMarks ℝ) := Real.exp (shellCutoff κ R h (n+1) w)
    let v (n : ℕ) (m : Measure ℝ) := Real.exp (pointCutoffLog κ R h n m)
    have hf (n) : Integrable (f n) μ := by
      have mf := shellCutoff_measurable κ R h (n+1)
      refine ⟨mf.exp.aestronglyMeasurable,?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      have hmap := lintegral_map (μ := μ) Real.measurable_exp.ennreal_ofReal mf
      change (∫⁻ w, ENNReal.ofReal (Real.exp (shellCutoff κ R h (n+1) w)) ∂μ) < ⊤
      have hl : μ.map (shellCutoff κ R h (n+1)) = levyLogLaw κ R h (delta n) :=
        physical_cutoff_law hk1 hk2 hR hh.1 n
      rw [← hmap, hl,
        cutoff_likelihood_mean_one hk1 hR (delta_pos n) hh.1]
      exact ENNReal.one_lt_top
    apply RareFactorLimit.nonnegative_factor_of_L1 μ shellPointProcess f
      (fun w => Real.exp (g h w)) v (fun n => (measurable_pointCutoffLog _ _ _ _).exp)
      (ae_of_all _ fun _ => (Real.exp_pos _).le) hf (ig h hh)
    · intro n
      exact (pointCutoff_factor_succ hk1 hk2 hR hh.1 n).fun_comp Real.exp
    · exact (hw h hh).comp (tendsto_add_atTop_nat 1)
  let L (h : ℝ) := if hh : h∈Icc (0:ℝ) H then (he h hh).choose else fun _ => (0:ℝ)
  refine ⟨L,?_,?_,?_⟩
  · intro h hh
    simp only [L,dite_eq_left hh]
    exact (he h hh).choose_spec.1
  · intro h m
    unfold L
    split
    · rename_i hh
      exact (he h hh).choose_spec.2.1 m
    · exact le_rfl
  · intro h hh
    simp only [L,dite_eq_left hh]
    exact (he h hh).choose_spec.2.2

theorem exact_point_process_family {κ R H : ℝ} (hk1 : 1<κ) (hk2 : κ<2) (hR : 0<R)
    (g : ℝ → (ℕ → CountMarks ℝ) → ℝ)
    (ig : ∀ h ∈ Icc 0 H, Integrable (fun w => Real.exp (g h w)) (fullTape κ R))
    (hw : ∀ h ∈ Icc 0 H, Tendsto
      (fun n => ∫ w, |Real.exp (shellCutoff κ R h n w)-Real.exp (g h w)| ∂fullTape κ R)
      atTop (𝓝 0)) :
    ∃ L : ℝ → Measure ℝ → ℝ,
      (∀ h ∈ Icc 0 H, Measurable (L h)) ∧ (∀ h m, 0 ≤ L h m) ∧
      (∀ h ∈ Icc 0 H,
        (fun w => Real.exp (g h w)) =ᵐ[fullTape κ R] (L h ∘ shellPointProcess)) ∧
      compare (fun h => reweight (fullTape κ R) (fun w => Real.exp (g h w)))
        (fun h => reweight ((fullTape κ R).map shellPointProcess) (L h)) (Icc (0:ℝ) H) 0 := by
  obtain ⟨L,mL,pL,eL⟩ := point_factors_infinite hk1 hk2 hR g ig hw
  let : StandardBorelSpace (ℕ → CountMarks ℝ) := RareCountMarksBorel.countableTape_standardBorel
  let : IsProbabilityMeasure (fullTape κ R) := fullTape_probability (zero_lt_one.trans hk1) hR
  let Θ := Icc (0:ℝ) H
  obtain ⟨K,J,hK,hJ,hp⟩ := RareObservedSufficiency.exact_observation_family
    (Θ := Θ) (fullTape κ R) shellPointProcess measurable_shellPointProcess
    (fun h w => ENNReal.ofReal (Real.exp (g h w))) (fun h m => ENNReal.ofReal (L h m))
    (fun h => (mL h h.property).ennreal_ofReal) (fun h => (eL h h.property).fun_comp ENNReal.ofReal)
  refine ⟨L,mL,pL,eL,K,J,hK,hJ,fun h hh => ?_⟩
  obtain ⟨hf,hg⟩ := hp ⟨h,hh⟩
  change K ∘ₘ reweight (fullTape κ R) (fun w => Real.exp (g h w)) =
    reweight ((fullTape κ R).map shellPointProcess) (L h) at hf
  change J ∘ₘ reweight ((fullTape κ R).map shellPointProcess) (L h) =
    reweight (fullTape κ R) (fun w => Real.exp (g h w)) at hg
  rw [hf,hg]
  exact ⟨fun _ _ => by simp,fun _ _ => by simp⟩

end RareCutoffCompound
