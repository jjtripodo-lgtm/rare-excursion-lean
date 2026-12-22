module

public import RareActualRawAttempts
public import RareRawRN
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open MeasureTheory Set
open RareRawRN

namespace RareWordCoordinates
variable {Y : Type*} [MeasurableSpace Y]

/-- Exact observable-coordinate equivalence, not an extra observed register. -/
def wordEquiv : (n : ℕ) → Word Y n ≃ᵐ (Fin n → Y)
  | 0 => by
    let _ : Unique (Word Y 0) := (inferInstance : Unique PUnit)
    let e := Equiv.ofUnique (Word Y 0) (Fin 0 → Y)
    refine ⟨e, ?_, ?_⟩
    · change Measurable (fun _ : Word Y 0 => (default : Fin 0 → Y))
      exact measurable_const
    · change Measurable (fun _ : Fin 0 → Y => (default : Word Y 0))
      exact measurable_const
  | n+1 => (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Y) (wordEquiv n)).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Y) 0).symm)

theorem nullCoordinates (μ : Measure Y) [IsProbabilityMeasure μ] :
    ∀ n, MeasurePreserving (wordEquiv (Y:=Y) n) (nullWord μ n)
      (Measure.pi (fun _ : Fin n => μ))
  | 0 => by
    refine ⟨(wordEquiv 0).measurable, ?_⟩
    ext S hS
    have hM : IsProbabilityMeasure ((nullWord μ 0).map (wordEquiv 0)) :=
      (Measure.isProbabilityMeasure_map_iff (wordEquiv 0).measurable.aemeasurable).2 (null_probability μ 0)
    by_cases hx : (default : Fin 0 → Y) ∈ S
    · have hUniv : S = univ := eq_univ_of_forall fun x => (Subsingleton.elim default x) ▸ hx
      rw [hUniv,measure_univ,measure_univ]
    · have hEmpty : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x =>
        fun h => hx ((Subsingleton.elim x default) ▸ h)
      rw [hEmpty,measure_empty,measure_empty]
  | n+1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Y) 0
    have h0 : MeasurePreserving (MeasurableEquiv.refl Y) μ μ := MeasurePreserving.id μ
    have h1 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Y) (wordEquiv n))
        (nullWord μ (n+1)) (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
      h0.prod (nullCoordinates μ n)
    exact h1.trans ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm e)

open RareRawPathLaw

/-- Conditioning on a fixed latent mask produces the actual heterogeneous
independent emission product on observable coordinates. The mask is a proof
index, not part of the output space. -/
theorem emissionCoordinates (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ (n : ℕ) (b : Fin n → Bool), MeasurePreserving (wordEquiv (Y:=Y) n) (emission μ ν n b)
      (Measure.pi (fun j : Fin n => cond (b j) ν μ))
  | 0, b => by
    have e : (fun j : Fin 0 => cond (b j) ν μ) = (fun _ => μ) :=
      funext (fun j => Fin.elim0 j)
    rw [e]
    exact nullCoordinates μ 0
  | n+1, b => by
    let w (j : Fin (n+1)) := cond (b j) ν μ
    let _ (j : Fin (n+1)) : IsProbabilityMeasure (w j) := by
      dsimp [w]
      cases b j <;> simp [cond] <;> infer_instance
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Y) 0
    have h0 : MeasurePreserving (MeasurableEquiv.refl Y) (w 0) (w 0) := MeasurePreserving.id _
    have h1 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Y) (wordEquiv n))
        (emission μ ν (n+1) b) ((w 0).prod (Measure.pi (fun j : Fin n => w j.succ))) :=
      h0.prod (emissionCoordinates μ ν n (fun j => b j.succ))
    exact h1.trans ((measurePreserving_piFinSuccAbove w 0).symm e)

end RareWordCoordinates
