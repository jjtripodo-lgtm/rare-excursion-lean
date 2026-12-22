module

public import RareCutoffCompound
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

open MeasureTheory Set Topology RareCutoffCompound
namespace RareCountMarksBorel

def pad (w : CountMarks ℝ) : ℕ × (ℕ → ℝ) :=
  (w.1, fun j => if h : j < w.1 then w.2 ⟨j,h⟩ else 0)

def padded : Set (ℕ × (ℕ → ℝ)) :=
  {p | ∀ j, p.1 ≤ j → p.2 j = 0}

theorem padded_measurable : MeasurableSet padded := by
  have he : padded = ⋂ j : ℕ, ({p : ℕ × (ℕ → ℝ) | p.1 ≤ j}ᶜ ∪
      {p : ℕ × (ℕ → ℝ) | p.2 j = 0}) := by
    ext p
    simp only [padded,mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff]
    exact forall_congr' fun _ => imp_iff_not_or
  rw [he]
  exact MeasurableSet.iInter fun j =>
    (((measurableSet_le measurable_fst measurable_const).compl).union
      (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd) measurable_const))

theorem pad_measurable : Measurable pad := by
  intro s hs
  change MeasurableSet[⨅ n : ℕ, MeasurableSpace.map (Sigma.mk n) inferInstance] (pad ⁻¹' s)
  rw [MeasurableSpace.measurableSet_iInf]
  intro n
  have mh : Measurable (fun w : Fin n → ℝ => pad ⟨n,w⟩) := by
    apply measurable_const.prodMk
    apply Measurable.of_eval
    intro j
    by_cases h : j < n
    · simpa [pad,h] using (measurable_pi_apply (⟨j,h⟩ : Fin n))
    · simp [h]
  exact mh hs

def padEquiv : CountMarks ℝ ≃ padded where
  toFun w := ⟨pad w, fun j h => dite_eq_right (not_lt_of_ge h)⟩
  invFun p := ⟨p.1.1, fun j => p.1.2 j⟩
  left_inv w := by
    cases w with
    | mk n w =>
      have he : (fun j : Fin n => (pad ⟨n,w⟩).2 (j:ℕ)) = w := by
        funext j
        simp [pad,j.isLt]
      exact congrArg (Sigma.mk n) he
  right_inv p := by
    apply Subtype.ext
    change pad ⟨p.val.1, fun j => p.val.2 j⟩ = p.val
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    by_cases hj : j < p.val.1
    · simp [pad,hj]
    · simpa [pad,hj] using (p.property j (Nat.le_of_not_lt hj)).symm

theorem inv_measurable : Measurable padEquiv.symm := by
  intro s hs
  have hpieces : ∀ n, MeasurableSet {p : padded | p.val.1 = n ∧
      (⟨n,fun j : Fin n => p.val.2 j⟩ : CountMarks ℝ) ∈ s} := by
    intro n
    exact (((measurable_fst.comp measurable_subtype_coe) (measurableSet_singleton n))).inter
      (((measurable_tag n).comp (Measurable.of_eval (fun j : Fin n =>
        (measurable_pi_apply (j:ℕ)).comp (measurable_snd.comp measurable_subtype_coe)))) hs)
  have he : padEquiv.symm ⁻¹' s = ⋃ n : ℕ, {p : padded | p.val.1 = n ∧
      (⟨n,fun j : Fin n => p.val.2 j⟩ : CountMarks ℝ) ∈ s} := by
    ext p
    simp only [mem_preimage,mem_iUnion,mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨p.val.1,rfl,h⟩
    · rintro ⟨n,rfl,h⟩
      exact h
  rw [he]
  exact MeasurableSet.iUnion hpieces

def padMeasurableEquiv : CountMarks ℝ ≃ᵐ padded where
  toEquiv := padEquiv
  measurable_toFun := pad_measurable.subtype_mk
  measurable_invFun := inv_measurable

theorem standardBorel_of_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] (e : α ≃ᵐ β) : StandardBorelSpace α := by
  let b := upgradeStandardBorel β
  let t : TopologicalSpace α := TopologicalSpace.induced e b.toTopologicalSpace
  let := t
  exact ⟨⟨t,e.measurableEmbedding.borelSpace ⟨rfl⟩,e.toEquiv.polishSpace_induced⟩⟩

theorem countMarks_standardBorel : StandardBorelSpace (CountMarks ℝ) := by
  let := padded_measurable.standardBorel
  exact standardBorel_of_equiv padMeasurableEquiv

theorem countableTape_standardBorel : StandardBorelSpace (ℕ → CountMarks ℝ) := by
  let := countMarks_standardBorel
  let t := upgradeStandardBorel (CountMarks ℝ)
  let : TopologicalSpace (CountMarks ℝ) := t.toTopologicalSpace
  let : BorelSpace (CountMarks ℝ) := t.toBorelSpace
  let : PolishSpace (CountMarks ℝ) := t.toPolishSpace
  exact standardBorel_of_polish (τ := Pi.topologicalSpace)

end RareCountMarksBorel
