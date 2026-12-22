module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace RareGroupProductNorm

/-- The exact finite Lp product law only for independent observation functions.
Overlapping candidate visit densities cannot be inserted here. -/
theorem independent_product {Ω ι : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (mf : ∀ i, Measurable (f i))
    (h : iIndepFun f ρ) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) :
    eLpNorm (fun w => ∏ i ∈ s, f i w) p ρ = ∏ i ∈ s, eLpNorm (f i) p ρ := by
  let g (x : ℝ) := ‖x‖ₑ ^ p.toReal
  have mg : Measurable g := (continuous_eNorm.measurable).pow_const _
  have hfg : iIndepFun (fun i => g ∘ f i) ρ := h.comp (fun _ => g) (fun _ => mg)
  have mfg (i : ι) : Measurable (g ∘ f i) := mg.comp (mf i)
  have hnon : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp'
    (Finset.measurable_prod _ (fun i _ => mf i)).aestronglyMeasurable]
  have heprod (w : Ω) : ‖∏ i ∈ s, f i w‖ₑ = ∏ i ∈ s, ‖f i w‖ₑ := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi,eNorm_mul,ih,Finset.prod_insert hi]
  have he (w : Ω) : ‖∏ i ∈ s, f i w‖ₑ ^ p.toReal = ∏ i ∈ s, (g ∘ f i) w := by
    rw [heprod]
    exact (ENNReal.prod_rpow_of_nonneg hnon).symm
  simp_rw [he]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ hfg mfg,
    ← ENNReal.prod_rpow_of_nonneg (by positivity : 0 ≤ 1/p.toReal)]
  apply Finset.prod_congr rfl
  intro i _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp' (mf i).aestronglyMeasurable]
  rfl

/-- Non-overlap, certified by injectivity of the disjoint union of the windows,
is sufficient for mutual independence of their observation vectors. -/
theorem independent_windows {Ω ι J X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (coord : J → Ω → X)
    (mc : ∀ j, Measurable (coord j)) (hc : iIndepFun coord ρ)
    {β : ι → Type*} (addr : (i : ι) × β i → J) (hinj : Function.Injective addr) :
    iIndepFun (fun i w (j : β i) => coord (addr ⟨i,j⟩) w) ρ := by
  let f (w : Ω) (s : (i : ι) × β i) := coord (addr s) w
  let P (i : ι) (j : β i) := ρ.map (coord (addr ⟨i,j⟩))
  have hp (i : ι) (j : β i) : IsProbabilityMeasure (P i j) :=
    (Measure.isProbabilityMeasure_map_iff (mc _).aemeasurable).mpr inferInstance
  let _ := hp
  let g (w : Ω) (i : ι) (j : β i) := coord (addr ⟨i,j⟩) w
  have mf : Measurable f := Measurable.of_eval (fun i => mc _)
  have mg : Measurable g := Measurable.of_eval (fun i => Measurable.of_eval (fun j => mc _))
  have e : ρ.map f = Measure.infinitePi (fun s : (i : ι) × β i => P s.1 s.2) :=
    (hc.precomp hinj).map_fun_eq_infinitePi_map (fun _ => mc _)
  have ee : ρ.map g = Measure.infinitePi (fun i => Measure.infinitePi (P i)) := by
    change ρ.map ((MeasurableEquiv.piCurry (fun (_ : ι) (_ : β _) => X)) ∘ f) = _
    rw [← Measure.map_map (MeasurableEquiv.measurable _) mf, e, Measure.infinitePi_map_piCurry]
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => Measurable.of_eval (fun j => mc _))).2
  change ρ.map g = _
  rw [ee]
  congr 1
  funext i
  change Measure.infinitePi (P i) = ρ.map ((fun v : (i : ι) → (j : β i) → X => v i) ∘ g)
  rw [← Measure.map_map (measurable_pi_apply i) mg,ee,Measure.infinitePi_map_eval]

end RareGroupProductNorm
