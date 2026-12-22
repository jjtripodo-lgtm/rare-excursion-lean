module

public import RareRawStationaryBlock
public import RareRawBlockDecomposition
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators
noncomputable section
namespace RareRawDeletionLaw
open RareRawStationaryBlock RareRawBlock

variable {Ω : Type*} [MeasurableSpace Ω]

def rev (n i : ℕ) : ℕ := if i<n then n-1-i else i

theorem rev_injective (n : ℕ) : Function.Injective (rev n) := by
  intro i j h
  unfold rev at h
  split at h <;> split at h <;> omega

def word (n : ℕ) (z : Fin n → ℝ) (i : ℕ) : ℝ := if hi : i<n then z ⟨i,hi⟩ else 0

theorem word_measurable (n : ℕ) : Measurable (word n) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j<n
  · simpa [word,hj] using (measurable_pi_apply (⟨j,hj⟩ : Fin n))
  · simp [word,hj]

def revFinite (A : ℕ → Ω → ℝ) (n : ℕ) (w : Ω) (i : Fin n) := A (rev n i) w

theorem revFinite_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ j, Measurable (A j)) (hi : iIndepFun A μ)
    (hd : ∀ j, Measure.map (A j) μ = Measure.map (A 0) μ) (n : ℕ) :
    Measure.map (revFinite A n) μ = Measure.map (fun w (j : Fin n) => A j w) μ := by
  have hc : Function.Injective (fun j : Fin n => rev n j) :=
    (rev_injective n).comp Fin.val_injective
  have h0 : Function.Injective (fun j : Fin n => (j : ℕ)) := Fin.val_injective
  unfold revFinite
  rw [(hi.precomp hc).map_fun_eq_pi_map (fun j : Fin n => (hA (rev n j)).aemeasurable),
    (hi.precomp h0).map_fun_eq_pi_map (fun j : Fin n => (hA j).aemeasurable)]
  simp only [hd]

theorem right_edge_word_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ j, Measurable (A j)) (hi : iIndepFun A μ)
    (hd : ∀ j, Measure.map (A j) μ = Measure.map (A 0) μ) (n : ℕ) (c : ℝ) :
    Measure.map (fun w => (Z c n (fun j => A j w),revFinite A n w)) μ =
      (Measure.map (fun w => Z c 0 (fun j => A j w)) μ).prod
        (Measure.map (fun w (j : Fin n) => A j w) μ) := by
  let f (w : Ω) := Z c n (fun j => A j w)
  let g (w : Ω) (j : Fin n) := A j w
  let q (z : Fin n → ℝ) (j : Fin n) := z ⟨rev n j, by
    have h := j.isLt
    rw [rev,ite_eq_left h]
    omega⟩
  have mq : Measurable q := Measurable.of_eval (fun _ => measurable_pi_apply _)
  have mf : Measurable f := (measurable_Z c n).comp (Measurable.of_eval hA)
  have mg : Measurable g := Measurable.of_eval (fun j => hA j)
  have he : q ∘ g = revFinite A n := rfl
  have hind := (right_edge_independent A hA hi c n).comp measurable_id mq
  have hn := hind.map_prod_eq_prod_map_map mf.aemeasurable (mq.comp mg).aemeasurable
  change Measure.map (fun w => (f w, (q ∘ g) w)) μ =
    (Measure.map (fun w => Z c 0 (fun j => A j w)) μ).prod (Measure.map g μ)
  rw [hn,he,revFinite_law μ A hA hi hd]
  have hs := map_iid_shift A hA hi hd n
  suffices hmap : Measure.map f μ = Measure.map (fun w => Z c 0 (fun j => A j w)) μ by rw [hmap]
  have hf' : f = Z c 0 ∘ (fun w j => A (n+j) w) := by
    funext w
    simp [f,Z]
  rw [hf']
  change Measure.map (Z c 0 ∘ fun w j => A (n+j) w) μ =
    Measure.map (Z c 0 ∘ fun w j => A j w) μ
  rw [← Measure.map_map (measurable_Z c 0) (Measurable.of_eval (fun j => hA (n+j))),
    hs,Measure.map_map (measurable_Z c 0) (Measurable.of_eval hA)]

/-- No randomisation of visits is introduced: the observed raw block read
backwards is the triangular recurrence with its genuine independent right edge. -/
theorem pathwise_backwards (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hA : ∀ j, Measurable (A j)) (hi : iIndepFun A μ)
    (hn : ∀ j w, 0 ≤ A j w) (q : ℝ≥0∞) (hq : q<1)
    (hm : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=q) (n : ℕ) (c : ℝ) :
    ∀ᵐ w ∂μ,
      let y := fun j => A j w
      let z := Z c n y
      let r := rest c (word n (revFinite A n w)) z n
      block c 0 (n+1) y = z-1+r ∧ block c 0 n y = r := by
  have hrec : ∀ᵐ w ∂μ, ∀ i, Z c i (fun j => A j w) =
      A i w*(c+Z c (i+1) (fun j => A j w)) :=
    ae_all_iff.2 (fun i => backward_recurrence A hA hi hn q hq hm c i)
  filter_upwards [hrec] with w hw
  let y := fun j => A j w
  let z := Z c n y
  let a := word n (revFinite A n w)
  have hrev (i : ℕ) (hi : i<n) : a i = A (n-1-i) w := by simp [a,word,revFinite,rev,hi]
  have hj : ∀ j ≤ n, forward c a z j = Z c (n-j) y := by
    intro j
    induction j with
    | zero => intro _; simp [forward,z]
    | succ j ih =>
      intro hj
      have hlt : j<n := by omega
      rw [forward,hrev j hlt,ih (Nat.le_trans (Nat.le_succ j) hj)]
      have he : n-1-j+1=n-j := by omega
      have he' : n-1-j=n-(j+1) := by omega
      rw [he',← he,← he',← hw]
  have hsum : block c 0 n y = rest c a z n := by
    unfold block rest
    simp only [Nat.zero_add]
    conv_lhs => rw [← Finset.sum_range_reflect (fun j => Z c j y - 1) n]
    apply Finset.sum_congr rfl
    intro j hj'
    have hlt := Finset.mem_range.mp hj'
    rw [hj (j+1) (by omega)]
    congr 2; omega
  refine ⟨?_,hsum⟩
  rw [← hsum]
  unfold block
  rw [Finset.sum_range_succ]
  simp only [Nat.zero_add]
  ring

end RareRawDeletionLaw


namespace RareRawDeletionLaw
open RareRawStationaryBlock RareRawBlock
variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_forward_fin (c : ℝ) (n i : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => forward c (word n p.2) p.1 i) := by
  induction i with
  | zero => exact measurable_fst
  | succ i ih =>
    refine (((measurable_pi_apply i).comp ((word_measurable n).comp measurable_snd))).mul ?_
    exact ih.const_add c

theorem measurable_rest_fin (c : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => rest c (word n p.2) p.1 n) := by
  unfold rest
  exact Finset.measurable_sum _ (fun i _ => (measurable_forward_fin c n (i+1)).sub_const 1)

/-- Exact unlabelled joint law of consecutive nested block sums, with
independent right edge and unchanged IID word. -/
theorem actual_block_pair_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ j, Measurable (A j)) (hi : iIndepFun A μ)
    (hd : ∀ j, Measure.map (A j) μ = Measure.map (A 0) μ)
    (hn : ∀ j w, 0 ≤ A j w) (q : ℝ≥0∞) (hq : q<1)
    (hm : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=q) (n : ℕ) (c : ℝ) :
    Measure.map (fun w => (block c 0 (n+1) (fun j => A j w), block c 0 n (fun j => A j w))) μ =
      Measure.map (fun p : ℝ × (Fin n → ℝ) =>
        (p.1-1+rest c (word n p.2) p.1 n,rest c (word n p.2) p.1 n))
        ((Measure.map (fun w => Z c 0 (fun j => A j w)) μ).prod
          (Measure.map (fun w (j : Fin n) => A j w) μ)) := by
  let f (p : ℝ × (Fin n → ℝ)) :=
    (p.1-1+rest c (word n p.2) p.1 n,rest c (word n p.2) p.1 n)
  let g (w : Ω) := (Z c n (fun j => A j w),revFinite A n w)
  have mr := measurable_rest_fin c n
  have mf : Measurable f := ((measurable_fst.sub_const 1).add mr).prodMk mr
  have mg : Measurable g := ((measurable_Z c n).comp (Measurable.of_eval hA)).prodMk
    (Measurable.of_eval (fun i => hA (rev n i)))
  have hlaw := right_edge_word_law μ A hA hi hd n c
  change _ = Measure.map f _
  rw [← hlaw,Measure.map_map mf mg]
  apply Measure.map_congr
  filter_upwards [pathwise_backwards μ A hA hi hn q hq hm n c] with w hw
  exact Prod.ext hw.1 hw.2

theorem telescoping_expected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (a c : ℝ) (g : ℝ → E) (hg : g 0 = 0) (n : ℕ) :
    (∫ w, g (a*block c 0 n (fun j => A j w)) ∂μ) =
      ∑ j ∈ Finset.range n,
        ((∫ w, g (a*block c 0 (j+1) (fun j => A j w)) ∂μ) -
        (∫ w, g (a*block c 0 j (fun j => A j w)) ∂μ)) := by
  let f (j : ℕ) := ∫ w, g (a*block c 0 j (fun i => A i w)) ∂μ
  have hf : f 0 = 0 := by simp [f,block,hg]
  change f n = ∑ j ∈ Finset.range n, (f (j+1)-f j)
  induction n with
  | zero => simp [hf]
  | succ n ih => rw [Finset.sum_range_succ,←ih]; abel

end RareRawDeletionLaw

end
