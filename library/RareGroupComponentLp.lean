module

public import RareGroupEnvelope

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace RareGroupComponentLp
open RareGroupEnvelope RareGroupWindows RareGroupAccepted

theorem measurable_visit {Y : Type*} [MeasurableSpace Y] (r : Y → ℝ) (mr : Measurable r)
    (i ℓ : ℕ) : Measurable (visit r i ℓ) :=
  Finset.measurable_prod _ fun j _ => mr.comp (measurable_pi_apply (i+j))

theorem measurable_component {Y L : Type*} [MeasurableSpace Y] [Fintype L]
    (p : L → ℝ) (len : L → ℕ) (r : Y → ℝ) (mr : Measurable r)
    (a : ℝ) (G S : Finset ℕ) : Measurable (component p len r a G S) := by
  classical
  unfold component
  apply Finset.measurable_sum
  intro f _
  split
  · exact measurable_const.mul (Finset.measurable_prod _ fun i _ =>
      measurable_const.mul (measurable_visit r mr i (len (f i))))
  · exact measurable_const

noncomputable def localWindow {Y L : Type*} [Fintype L]
    (p : L → ℝ) (len : L → ℕ) (r : Y → ℝ) (S : Finset ℕ) (n : ℕ) (i : S)
    (z : window S n i → Y) : ℝ := by
  classical
  exact ∑ l, if admissible n i (len l) then
    p l * ∏ j ∈ Finset.range (len l), if hj : j < next S n i-i then r (z ⟨j,hj⟩) else 0 else 0

theorem measurable_localWindow {Y L : Type*} [MeasurableSpace Y] [Fintype L]
    (p : L → ℝ) (len : L → ℕ) (r : Y → ℝ) (mr : Measurable r)
    (S : Finset ℕ) (n : ℕ) (i : S) : Measurable (localWindow p len r S n i) := by
  classical
  unfold localWindow
  apply Finset.measurable_sum
  intro l _
  split
  · apply Measurable.const_mul
    apply Finset.measurable_prod
    intro j _
    split
    · exact mr.comp (measurable_pi_apply _)
    · exact measurable_const
  · exact measurable_const

theorem local_eq_truncate {Y L : Type*} [Fintype L]
    (p : L → ℝ) (len : L → ℕ) (r : Y → ℝ) (S : Finset ℕ)
    (n : ℕ) (i : S) (hEnd : ∀ l, (i:ℕ)+len l ≤ n) (w : ℕ → Y) :
    localWindow p len r S n i (fun j => w (address S n ⟨i,j⟩)) =
      truncate p len r S n i w := by
  classical
  unfold localWindow truncate
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : admissible n i (len l)
  · simp only [ite_eq_left h]
    congr 1
    unfold visit
    apply Finset.prod_congr rfl
    intro j hj
    have h₁ : j < len l := Finset.mem_range.mp hj
    have h₂ : j < next S n i-i := by
      rcases lt_or_eq_of_le (next_le_end S n i) with h' | h'
      · have := h h'
        omega
      · have := hEnd l
        omega
    rw [dite_eq_left h₂]
    rfl
  · simp [h]

/-- True Lp cost of the multiple-visit term from one specified accepted set.
Each truncated visit is confined to its pre-next-start observation window.
No independent-products bound is applied to the original overlapping candidates. -/
theorem component_norm {Ω Y L : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype L]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (data : ℕ → Ω → Y)
    (md : ∀ j, Measurable (data j)) (hd : iIndepFun data ρ)
    (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (len : L → ℕ)
    (r : Y → ℝ) (mr : Measurable r) (hr : ∀ y, 0 ≤ r y)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (G S : Finset ℕ) (n : ℕ)
    (hS : S ⊆ Finset.range n) (hEnd : ∀ i ∈ S, ∀ l, i+len l ≤ n)
    {b K : ℝ≥0∞} (hb : b ≠ 0) (hb' : b ≠ ∞)
    (hK : ∀ i ∈ S, eLpNorm (fun w => single p len r i (fun j => data j w)) b ρ ≤ K) :
    eLpNorm (fun w => component p len r a G S (fun j => data j w)) b ρ ≤
      (ENNReal.ofReal a*K)^S.card := by
  let U (i : S) (w : Ω) := truncate p len r S n i (fun j => data j w)
  have he (i : S) : U i =
      fun w => localWindow p len r S n i (fun j => data (address S n ⟨i,j⟩) w) := by
    funext w
    exact (local_eq_truncate p len r S n i (hEnd i i.prop) (fun j => data j w)).symm
  have mU (i : S) : Measurable (U i) := by
    rw [he i]
    exact (measurable_localWindow p len r mr S n i).comp
      (Measurable.of_eval (fun j => md _))
  have iU : iIndepFun U ρ := by
    have hh := (RareGroupProductNorm.independent_windows ρ data md hd (address S n)
      (address_injective S n)).comp _ (fun i => measurable_localWindow p len r mr S n i)
    convert hh using 1
    funext i
    exact he i
  have hU (i : S) : eLpNorm (U i) b ρ ≤ K :=
    (eLpNorm_mono_real (mU i).aestronglyMeasurable fun w => by
      have hh := truncate_le p hp len r hr S n i (fun j => data j w)
      rw [Real.norm_of_nonneg hh.1]
      exact hh.2).trans (hK i i.prop)
  have mC : Measurable (fun w => component p len r a G S (fun j => data j w)) :=
    (measurable_component p len r mr a G S).comp (Measurable.of_eval md)
  calc
    _ ≤ eLpNorm (a^S.card • fun w => ∏ i : S, U i w) b ρ := by
      apply eLpNorm_mono_real mC.aestronglyMeasurable
      intro w
      have hh := component_le p hp len r hr ha ha' G S n hS (fun j => data j w)
      rw [Real.norm_of_nonneg hh.1]
      exact hh.2
    _ = ENNReal.ofReal (a^S.card) * ∏ i : S, eLpNorm (U i) b ρ := by
      rw [eLpNorm_const_smul,Real.eNorm_eq_ofReal (pow_nonneg ha _),
        RareGroupProductNorm.independent_product ρ Finset.univ U mU iU hb hb']
    _ ≤ _ := by
      rw [ENNReal.ofReal_pow ha, mul_pow]
      apply mul_le_mul_right
      simpa only [Finset.prod_const,Fintype.card_coe,Finset.card_univ] using
        (Finset.prod_le_prod (s := Finset.univ) fun i _ => hU i)

end RareGroupComponentLp
