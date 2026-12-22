module

public import RarePaddedAffineProduct
public import RareSpatialFamilyProduct
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace RareAncillaryPadding
variable {Y I X : Type*} [MeasurableSpace Y] [Fintype I] [MeasurableSpace X]

noncomputable def appendKernel (n : I → ℕ) (μ : Measure Y) [IsProbabilityMeasure μ] :
    Kernel ((i : I) → Fin (n i) → Y) (I → ℕ → Y) :=
  let F := (i : I) → Fin (n i) → Y
  let P := Measure.pi (fun _ : I => Measure.infinitePi (fun _ : ℕ => μ))
  (Kernel.id ×ₖ Kernel.const F P).map (fun z i => append (n i) (z.1 i,z.2 i))

theorem appendKernel_markov (n : I → ℕ) (μ : Measure Y) [IsProbabilityMeasure μ] :
    IsMarkovKernel (appendKernel n μ) := by
  let F := (i : I) → Fin (n i) → Y
  let P := Measure.pi (fun _ : I => Measure.infinitePi (fun _ : ℕ => μ))
  have m : Measurable (fun (z : F × (I → ℕ → Y)) i => append (n i) (z.1 i,z.2 i)) :=
    Measurable.of_eval (fun i => (append_measurable (n i)).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)))
  unfold appendKernel
  exact Kernel.IsMarkovKernel.map _ m

theorem appendKernel_product_law (n : I → ℕ) (μ : Measure Y) [IsProbabilityMeasure μ]
    (Q : (i : I) → Measure (Fin (n i) → Y)) [∀ i, IsProbabilityMeasure (Q i)] :
    appendKernel n μ ∘ₘ Measure.pi Q =
      (Measure.pi (fun i => (Q i).prod (Measure.infinitePi (fun _ : ℕ => μ)))).map
        (fun z i => append (n i) (z i)) := by
  let F := (i : I) → Fin (n i) → Y
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let P' := Measure.pi (fun _ : I => P)
  let z (xy : F × (I → ℕ → Y)) (i : I) := (xy.1 i,xy.2 i)
  let f (w : (i : I) → ((Fin (n i) → Y) × (ℕ → Y))) (i : I) := append (n i) (w i)
  have mz : Measurable z := Measurable.of_eval (fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have mf : Measurable f := Measurable.of_eval (fun i => (append_measurable (n i)).comp (measurable_pi_apply i))
  change ((Kernel.id ×ₖ Kernel.const F P').map (f ∘ z)) ∘ₘ Measure.pi Q = _
  rw [← Measure.map_comp _ _ (mf.comp mz),← Measure.compProd_eq_comp_prod,
    Measure.compProd_const,← Measure.map_map mf mz,RareGroupedSource.pi_zip Q (fun _ => P)]

/-- The padded finite affine product and the stationary product are close on
every event, for a parameter-independent Markov kernel which appends genuine
independent null emissions to each finite word. -/
theorem append_affine_event {Y I : Type*} [MeasurableSpace Y] [Fintype I]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ)
    (mr : Measurable r) (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    {a q : ℝ} (ha : 0≤a) (hq : 0<q) (hq1 : q<1) (d : ℕ)
    (n : I → ℕ) (G : I → Finset ℕ) (y₀ : Y) (hfit : ∀ i j, j∈G i → j+(d+1)≤n i)
    (hsmall : ∀ i, ((G i).card:ℝ)*a≤1/2) 
    (S : Set (I → ℕ → Y)) (mS : MeasurableSet S) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let M (i : I) := (Measure.pi (fun _ : Fin (n i) => μ)).withDensity
      (fun y => ENNReal.ofReal (affine r a q (n i) d (G i) y₀ y))
    |(appendKernel n μ ∘ₘ Measure.pi M).real S -
      (Measure.pi (fun i => P.withDensity (fun w => ENNReal.ofReal (stationaryAffine r a q (G i) w)))).real S|
      ≤ 2*Real.sqrt (∑ i, 2*((G i).card:ℝ)*a*q^(d+1)) := by
  dsimp only
  let M (i : I) := (Measure.pi (fun _ : Fin (n i) => μ)).withDensity
    (fun y => ENNReal.ofReal (affine r a q (n i) d (G i) y₀ y))
  let (i : I) : IsProbabilityMeasure (M i) := by
    obtain ⟨hp,hi,hm⟩ := RareGroupLikelihood.physical_group_linear_density_normalized μ r ir hr h1
      ha hq.le hq1.le (n i) d (G i) (hfit i) y₀ (hsmall i)
    let v := affine r a q (n i) d (G i) y₀
    have hv (x : Fin (n i) → Y) : 0≤v x := (by norm_num : (0:ℝ)≤1/2).trans (hp x)
    have hiv : Integrable v (Measure.pi (fun _ : Fin (n i) => μ)) := hi
    have hmv : (∫ x, v x ∂Measure.pi (fun _ : Fin (n i) => μ))=1 := hm
    refine ⟨?_⟩
    change ((Measure.pi (fun _ : Fin (n i) => μ)).withDensity (fun x => ENNReal.ofReal (v x))) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hiv (ae_of_all _ hv),hmv,ENNReal.ofReal_one]
  change |(appendKernel n μ ∘ₘ Measure.pi M).real S - _| ≤ _
  rw [appendKernel_product_law n μ M]
  exact padded_product μ r mr hr ir h1 ha hq hq1 d n G y₀ hfit hsmall S mS
end RareAncillaryPadding
