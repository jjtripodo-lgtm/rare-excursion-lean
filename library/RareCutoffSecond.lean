module

public import RareCutoffCountMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace RareCutoffCompound
noncomputable section

section Marks
variable {E ι : Type*} [MeasurableSpace E] [Fintype ι]
variable (μ : Measure E) [IsProbabilityMeasure μ]

/-- A product of identical mark laws, indexed by an arbitrary finite type. -/
abbrev marks := Measure.pi (fun _ : ι => μ)

def addMarks (F : E → ℝ) (w : ι → E) : ℝ := ∑ i, F (w i)

theorem addMarks_L2 (F : E → ℝ) (hf : MemLp F 2 μ) :
    MemLp (addMarks (ι := ι) F) 2 (marks (ι := ι) μ) :=
  memLp_finsetSum Finset.univ (fun i _ =>
    hf.comp_measurePreserving (measurePreserving_eval (fun _ : ι => μ) i))

theorem addMarks_mean (F : E → ℝ) (hf : MemLp F 2 μ) :
    (∫ w, addMarks (ι := ι) F w ∂marks (ι := ι) μ) = (Fintype.card ι:ℝ)*(∫ x, F x ∂μ) := by
  unfold addMarks
  have hi (i : ι) := hf.comp_measurePreserving (measurePreserving_eval (fun _ : ι => μ) i)
  have he (i : ι) : (∫ w : ι → E, F (w i) ∂marks (ι := ι) μ) = ∫ x, F x ∂μ := by
    have hmap : (marks (ι := ι) μ).map (fun w => w i) = μ :=
      (measurePreserving_eval (fun _ : ι => μ) i).map_eq
    have hm : AEStronglyMeasurable F ((marks (ι := ι) μ).map (fun w => w i)) :=
      hmap.symm ▸ hf.aestronglyMeasurable
    exact (integral_map (measurable_pi_apply i).aemeasurable hm).symm.trans
      (congrArg (fun ν : Measure E => ∫ x, F x ∂ν) hmap)
  rw [integral_finsetSum Finset.univ (f := fun (i : ι) (w : ι → E) => F (w i)) (fun i _ => (hi i).integrable one_le_two)]
  simp_rw [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem addMarks_variance (F : E → ℝ) (hf : MemLp F 2 μ) :
    variance (addMarks (ι := ι) F) (marks (ι := ι) μ) = (Fintype.card ι:ℝ)*variance F μ := by
  have he : addMarks (ι := ι) F = ∑ i : ι, fun w => F (w i) := by
    funext w
    simp only [addMarks,Finset.sum_apply]
  rw [he,variance_sum_pi (X := fun _ : ι => F) (fun _ => hf)]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem shifted_addMarks_moments (F : E → ℝ) (hf : MemLp F 2 μ) (b : ℝ) :
    let Q := marks (ι := ι) μ
    let S := fun w : ι → E => b+addMarks F w
    let m := ∫ x, F x ∂μ
    let v := ∫ x, F x^2 ∂μ
    let n : ℝ := Fintype.card ι
    MemLp S 2 Q ∧ (∫ x, S x ∂Q) = b+n*m ∧ (∫ x, S x^2 ∂Q) = n*(v-m^2)+(b+n*m)^2 := by
  dsimp only
  let T := addMarks (ι := ι) F
  let S := fun w => b+T w
  let Q := marks (ι := ι) μ
  let n : ℝ := Fintype.card ι
  have ht : MemLp T 2 Q := addMarks_L2 μ F hf
  have hs : MemLp S 2 Q := (memLp_const b).add ht
  have hmean : (∫ w, S w ∂Q) = b+n*(∫ x, F x ∂μ) := by
    change (∫ w : ι → E, b+T w ∂Q) = _
    have hb : Integrable (fun _ : ι → E => b) Q := integrable_const _
    rw [integral_add hb (ht.integrable one_le_two),addMarks_mean μ F hf]
    simp [n]
  have hvs : variance S Q = variance T Q := by
    simpa only [S,add_comm b] using variance_add_const ht.aestronglyMeasurable b
  have he := variance_eq_sub hs
  rw [hvs,addMarks_variance μ F hf, variance_eq_sub hf] at he
  change (n * ((∫ x, F x^2 ∂μ)-(∫ x, F x ∂μ)^2)) =
    (∫ x, S x^2 ∂Q)-(∫ x, S x ∂Q)^2 at he
  rw [hmean] at he
  exact ⟨hs,hmean,sub_eq_iff_eq_add.mp he.symm⟩
end Marks

theorem marks_first_second {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (F : E → ℝ) (hf : MemLp F 2 μ) (n : ℕ) (b : ℝ) :
    let μn := Measure.pi (fun _ : Fin n => μ)
    let S := fun w : Fin n → E => b + ∑ i : Fin n, F (w i)
    let m := ∫ x, F x ∂μ
    let v := ∫ x, F x^2 ∂μ
    MemLp S 2 μn ∧ (∫ x, S x ∂μn) = b+(n:ℝ)*m ∧
      (∫ x, S x^2 ∂μn) = (n:ℝ)*(v-m^2)+(b+(n:ℝ)*m)^2 := by
  simpa only [Fintype.card_fin,marks,addMarks] using shifted_addMarks_moments (ι := Fin n) μ F hf b

end
end RareCutoffCompound
