module

public import RareFiniteCharacteristicGrid
public import RareLeCamWeakUI
public import RareGridComparison
public import RareRectangles

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory
namespace RareGridMain
open RareFiniteCharacteristicGrid RareGridComparison RareRectangles

/-- Finite-grid characteristic convergence and exact mean one imply two
actual comparison kernels, uniformly over the fixed grid and measurable events. -/
theorem finite_grid_comparison
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] {k : ℕ}
    (U : ∀ n, Ω n → Grid k) (V : Ξ → Grid k)
    (hU : ∀ n, Measurable (U n)) (hV : Measurable V)
    (h : ∀ t : Grid k, Tendsto (fun n => charFun ((μ n).map (U n)) t) atTop
      (𝓝 (charFun (ν.map V) t)))
    (hf : ∀ n j, Integrable (fun x => toLikelihood (U n x) j) (μ n))
    (hg : ∀ j, Integrable (fun x => toLikelihood (V x) j) ν)
    (hmf : ∀ n j, ∫ x, toLikelihood (U n x) j ∂(μ n) = 1)
    (hmg : ∀ j, ∫ x, toLikelihood (V x) j ∂ν = 1) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      ∃ K : Kernel (Ω n) Ξ, ∃ L : Kernel Ξ (Ω n),
      IsMarkovKernel K ∧ IsMarkovKernel L ∧ ∀ j,
        (∀ S : Set Ξ, MeasurableSet S →
          |(reweight ν (fun x => toLikelihood (V x) j)).real S -
           (K ∘ₘ reweight (μ n) (fun x => toLikelihood (U n x) j)).real S| ≤ ε) ∧
        (∀ S : Set (Ω n), MeasurableSet S →
          |(reweight (μ n) (fun x => toLikelihood (U n x) j)).real S -
           (L ∘ₘ reweight ν (fun x => toLikelihood (V x) j)).real S| ≤ ε) := by
  classical
  intro ε hε
  let η := ε/10
  have hη : 0 < η := by dsimp [η]; positivity
  let A (n : ℕ) := toLikelihood ∘ U n
  let B := toLikelihood ∘ V
  let f (n : ℕ) (j : Fin k) (x : Ω n) := A n x j
  let g (j : Fin k) (x : Ξ) := B x j
  have mA (n : ℕ) : Measurable (A n) := (continuous_toLikelihood k).measurable.comp (hU n)
  have mB : Measurable B := (continuous_toLikelihood k).measurable.comp hV
  have mf (n : ℕ) (j : Fin k) : Measurable (f n j) := (measurable_pi_apply j).comp (mA n)
  have mg (j : Fin k) : Measurable (g j) := (measurable_pi_apply j).comp mB
  have nf (n : ℕ) (j : Fin k) (x : Ω n) : 0 ≤ f n j x := (Real.exp_pos _).le
  have ng (j : Fin k) (x : Ξ) : 0 ≤ g j x := (Real.exp_pos _).le
  have hweak (i : Fin k) (T : ℝ → ℝ) (hT : Continuous T) (hTb : ∃ b, ∀ x, |T x| ≤ b) :
      Tendsto (fun n => ∫ x, T (f n i x) ∂(μ n)) atTop (𝓝 (∫ x, T (g i x) ∂ν)) := by
    obtain ⟨b,hb⟩ := hTb
    exact likelihood_tests μ ν U V hU hV h (T ∘ (fun x => x i))
      (hT.comp (continuous_apply i)) b (fun x => hb _)
  have hF := RareLeCamQuantization.eventual_joint_tail_of_weak_tests μ f ν g
    mf mg hf hg nf ng hmf hmg hweak η hη
  have hG := RareLeCamQuantization.eventual_joint_tail_of_weak_tests (fun _ : ℕ => ν)
    (fun _ => g) ν g (fun _ => mg) mg (fun _ => hg) hg (fun _ => ng) ng
    (fun _ => hmg) hmg (fun _ _ _ _ => tendsto_const_nhds) η hη
  obtain ⟨M,hMF,hMG⟩ := (hF.and hG).exists
  have hMG' := hMG.exists.choose_spec
  obtain ⟨C,m,cuts,hCM,hMC,hcuts,hnull⟩ := exists_cuts ν B mB (δ := η/2) (M := M) (by positivity)
  let r (n : ℕ) := label C cuts ∘ A n
  let s := label C cuts ∘ B
  let o : Label k m := none
  have mr (n : ℕ) : Measurable (r n) := (label_measurable C cuts).comp (mA n)
  have ms : Measurable s := (label_measurable C cuts).comp mB
  let rep (l : Label k m) : X k := if hl : ∃ x : X k, (∀ j, 0≤x j) ∧ label C cuts x = l
    then Classical.choose hl else 0
  let c (j : Fin k) (l : Label k m) := if l = none then 0 else rep l j
  have hco (j : Fin k) : c j o = 0 := ite_eq_left rfl
  have hclose (x : X k) (hx : ∀ j, 0≤x j) (hn : label C cuts x ≠ none) (j : Fin k) :
      |x j - c j (label C cuts x)| ≤ η := by
    have hex : ∃ y : X k, (∀ j, 0≤y j) ∧ label C cuts y = label C cuts x := ⟨x,hx,rfl⟩
    have heR : rep (label C cuts x) = Classical.choose hex := dite_eq_left hex
    have hrN := (Classical.choose_spec hex).1
    have hrL := (Classical.choose_spec hex).2
    obtain ⟨l,hl⟩ : ∃ l, label C cuts x = some l := by
      cases hxL : label C cuts x <;> simp_all
    have hv := same_label_close (show 0 < η/2 by positivity) hMC cuts hcuts x
      (Classical.choose hex) hx hrN l hl (hrL.trans hl) j
    simpa only [show 2*(η/2)=η by ring,c,ite_eq_right hn,heR] using hv
  have hcf : ∀ᶠ n in atTop, ∀ j x, r n x ≠ o → |f n j x-c j (r n x)| ≤ η :=
    Eventually.of_forall (fun n j x h => hclose (A n x) (fun j => nf n j x) h j)
  have hcg : ∀ j x, s x ≠ o → |g j x-c j (s x)| ≤ η :=
    fun j x h => hclose (B x) (fun j => ng j x) h j
  have hfO : ∀ᶠ n in atTop, ∀ j, (∫ x in {x | r n x = o}, f n j x ∂(μ n)) ≤ η := by
    filter_upwards [hMF] with n hn j
    apply le_trans _ (hn j).le
    apply setIntegral_mono_set (hf n j).integrableOn (ae_of_all _ (nf n j))
    exact Filter.Eventually.of_forall fun x hx => by
      obtain ⟨i,hi⟩ := (label_null_iff C cuts (A n x)).mp hx
      exact ⟨i,hCM.trans hi⟩
  have hgO (j : Fin k) : (∫ x in {x | s x = o}, g j x ∂ν) ≤ η := by
    apply le_trans _ (hMG' j).le
    apply setIntegral_mono_set (hg j).integrableOn (ae_of_all _ (ng j))
    exact Filter.Eventually.of_forall fun x hx => by
      obtain ⟨i,hi⟩ := (label_null_iff C cuts (B x)).mp hx
      exact ⟨i,hCM.trans hi⟩
  have hMass (l : Label k m) (hl : l≠o) :
      Tendsto (fun n => (μ n).real {x | r n x = l}) atTop (𝓝 (ν.real {x | s x = l})) := by
    cases l with
    | none => exact (hl rfl).elim
    | some a =>
      apply likelihood_counts μ ν U V hU hV h (fac C cuts a)
        (fun z hz => (facet_info C cuts a hz).1) {x | label C cuts x = some a}
        (label_measurable C cuts (measurableSet_singleton _)) (facet_in C cuts a)
        (facet_out C cuts a)
      intro G hG
      obtain ⟨_,j,z,hz,he⟩ := facet_info C cuts a hG
      rw [show {x | G (toLikelihood (V x)) = 0} = {x | B x j = z} by
        ext x; exact he (B x)]
      exact hnull j z hz
  filter_upwards [eventual_transport μ ν r s o mr ms f g hf hg nf ng hmf hmg c hco η hη
    hcf hcg hfO hgO hMass] with n hn
  refine ⟨transport ν s (r n) (mr n),transport (μ n) (r n) s ms,
    markov_transport ν s (r n) (mr n), markov_transport (μ n) (r n) s ms, fun j => ⟨?_,?_⟩⟩
  · intro S hS
    exact ((hn j).1 S hS).trans (by dsimp [η]; linarith)
  · intro S hS
    exact ((hn j).2 S hS).trans (by dsimp [η]; linarith)

end RareGridMain
