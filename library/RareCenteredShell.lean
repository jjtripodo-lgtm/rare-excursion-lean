module

public import RareCutoffMomentAssembly
public import RareCutoffPowerMoment

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory
namespace RareCutoffCompound
noncomputable section

def centeredTape {E : Type*} [MeasurableSpace E] (ν : Measure E) (F : E → ℝ) :
    CountMarks E → ℝ :=
  fun w => -(∫ x, F x ∂ν) + ∑ i : Fin w.1, F (w.2 i)

/-- First and second centered moments on one actual count/mark tape. This
single tape can be used by every likelihood coordinate of a finite grid. -/
theorem normalized_centered_tape {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsFiniteMeasure ν] (hn : ν univ ≠ 0) (F : E → ℝ) (mF : Measurable F) (hf : MemLp F 2 ν) :
    let μ := tapeLaw (ν.real univ) (normalization ν)
    MemLp (centeredTape ν F) 2 μ ∧ (∫ w, centeredTape ν F w ∂μ) = 0 ∧
      (∫ w, (centeredTape ν F w)^2 ∂μ) = ∫ x, (F x)^2 ∂ν := by
  dsimp only
  let M := ν.real univ
  let b := -(∫ x, F x ∂ν)
  let μ := tapeLaw M (normalization ν)
  let H := centeredTape ν F
  let Q := law M b (normalization ν) F
  have hM : 0 < M := ENNReal.toReal_pos hn (measure_ne_top _ _)
  have : IsProbabilityMeasure (normalization ν) := normalization_probability ν hn
  have : IsProbabilityMeasure μ := tapeLaw_probability M hM.le (normalization ν)
  have hFn : MemLp F 2 (normalization ν) := hf.smul_measure (ENNReal.inv_ne_top.mpr hn)
  have hmH : Measurable H := sum_marks_measurable b F mF
  have hmp : MeasurePreserving H μ Q := ⟨hmH,rfl⟩
  have h := law_first_second M b hM.le (normalization ν) F mF hFn
  have hnInt (g : E → ℝ) : M * (∫ x, g x ∂normalization ν) = ∫ x, g x ∂ν := by
    rw [normalization,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
    change M*(M⁻¹*(∫ x, g x ∂ν)) = _
    field_simp [hM.ne']
  have hi : MemLp H 2 μ := h.1.comp_measurePreserving hmp
  have h1 : (∫ w, H w ∂μ) = 0 := by
    have he : (∫ x, H x ∂μ) = (∫ x : ℝ, x ∂Q) := by
      exact (integral_map hmH.aemeasurable (f := fun x : ℝ => x)
        measurable_id.aestronglyMeasurable).symm.trans
        (congrArg (fun ρ : Measure ℝ => ∫ x : ℝ, x ∂ρ) hmp.map_eq)
    rw [he,h.2.1,hnInt]
    simp [b]
  have h2 : (∫ w, H w^2 ∂μ) = ∫ x, F x^2 ∂ν := by
    have he : (∫ x, H x^2 ∂μ) = (∫ x : ℝ, x^2 ∂Q) := by
      exact (integral_map hmH.aemeasurable (f := fun x : ℝ => x^2)
        (measurable_id.pow_const _).aestronglyMeasurable).symm.trans
        (congrArg (fun ρ : Measure ℝ => ∫ x : ℝ, x^2 ∂ρ) hmp.map_eq)
    rw [he,h.2.2,hnInt,hnInt]
    simp [b]
  exact ⟨hi,h1,h2⟩

end
end RareCutoffCompound
