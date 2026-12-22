module

public import RareShellPointProcess
public import RareShellActualProjection
public import RarePoissonLikelihoodJoin

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal
namespace RareCutoffCompound
noncomputable section

theorem marked_support {E : Type*} [MeasurableSpace E] {S : Set E}
    (hS : MeasurableSet S) (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ)
    (hμ : ∀ᵐ x ∂μ, x ∈ S) :
    ∀ᵐ w ∂tapeLaw r μ, ∀ i : Fin w.1, w.2 i ∈ S := by
  let T := {w : CountMarks E | ¬ ∀ i : Fin w.1, w.2 i ∈ S}
  have mT : MeasurableSet T := by
    change MeasurableSet[⨅ n : ℕ, MeasurableSpace.map (Sigma.mk n) inferInstance] T
    rw [MeasurableSpace.measurableSet_iInf]
    intro n
    change MeasurableSet ({w : Fin n → E | ∀ i, w i ∈ S}ᶜ)
    apply MeasurableSet.compl
    rw [show {w : Fin n → E | ∀ i, w i ∈ S} = ⋂ i, (fun w : Fin n → E => w i) ⁻¹' S by
      ext w; simp]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i hS
  apply ae_iff.mpr
  change tapeLaw r μ T = 0
  rw [tapeLaw,Measure.sum_apply _ mT]
  apply tsum_eq_zero_iff.2
  intro n
  rw [smul_apply,Measure.map_apply (measurable_tag n) mT,smul_eq_mul]
  have h (i : Fin n) : ∀ᵐ w ∂Measure.pi (fun _ : Fin n => μ), w i ∈ S :=
    (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hμ
  have e : (Measure.pi (fun _ : Fin n => μ)) ((fun w => (⟨n,w⟩ : CountMarks E)) ⁻¹' T) = 0 :=
    ae_iff.mp (ae_all_iff.2 h)
  rw [e,mul_zero]

def shellRegion : ℕ → Set ℝ
  | 0 => Ioi (delta 0)
  | i+1 => Ioc (delta (i+1)) (delta i)

theorem shellRegion_measurable (i : ℕ) : MeasurableSet (shellRegion i) := by
  cases i <;> simp [shellRegion,measurableSet_Ioi,measurableSet_Ioc]

theorem shellTape_support {κ R : ℝ} (hk : 0<κ) (hR : 0<R) (i : ℕ) :
    ∀ᵐ w ∂shellTape κ R i, ∀ j : Fin w.1, w.2 j ∈ shellRegion i := by
  have := shellSeq_finite hk hR.le i
  have := normalization_probability (shellSeq κ R i) (shellSeq_nonzero hk hR i)
  unfold shellTape
  apply marked_support (shellRegion_measurable i)
  have hAC : normalization (shellSeq κ R i) ≪ shellSeq κ R i := by
    unfold normalization
    exact Measure.smul_absolutelyContinuous
  apply hAC.ae_le
  have e : shellSeq κ R i = (RarePoissonIntensity.intensity κ R).restrict (shellRegion i) := by
    cases i <;> rfl
  rw [e]
  exact ae_restrict_mem (shellRegion_measurable i)

theorem fullTape_support {κ R : ℝ} (hk : 0<κ) (hR : 0<R) :
    ∀ᵐ w ∂fullTape κ R, ∀ i, ∀ j : Fin (w i).1, (w i).2 j ∈ shellRegion i := by
  let : ∀ i, IsProbabilityMeasure (shellTape κ R i) := fun i => shellTape_prob hk hR i
  apply ae_all_iff.2
  intro i
  exact (measurePreserving_eval_infinitePi (shellTape κ R) i).quasiMeasurePreserving.ae
    (shellTape_support hk hR i)

end
end RareCutoffCompound
