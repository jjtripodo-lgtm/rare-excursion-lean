module

public import RareRawDeletionLaw
public import ExcursionResidualWord
public import RareBlockBudgets

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators
noncomputable section
namespace RareHeavyWordBounds
open RareRawDeletionLaw RareRawBlock RareRawStationaryBlock

variable {Ω : Type*} [MeasurableSpace Ω]

theorem prefix_forward_congr (c z : ℝ) (A B : ℕ → ℝ) (n : ℕ)
    (h : ∀ j<n, A j = B j) : forward c A z n = forward c B z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forward,forward,h n (Nat.lt_succ_self n),ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

theorem T_eq_partialSum (A : ℕ → ℝ) (n : ℕ) :
    T A n = ExcursionPerpetuityAtRoot.partialSum (fun j (_ : Unit) => A j) (n+1) ()-1 := by
  have hprod (j : ℕ) : Q A j = ∏ i ∈ Finset.range j, A i := by
    induction j with
    | zero => simp [Q]
    | succ j ih => rw [Q,Finset.prod_range_succ,ih,mul_comm]
  rw [T,ExcursionPerpetuityAtRoot.partialSum,Finset.sum_range_succ']
  simp only [Finset.prod_range_zero]
  simp_rw [hprod]
  ring

theorem from_zero_mean (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (_hn : ∀ i w, 0≤A i w) (hi : iIndepFun A μ)
    {q : ℝ} (hq : 0<q) (hq1 : q<1)
    (hIA : ∀ n, Integrable (A n) μ) (hEq : ∀ n, (∫ w, A n w ∂μ)=q) (n : ℕ) :
    let U := fun w => forward ((1-q)/q) (fun i => A i w) 0 n
    Integrable U μ ∧ (∫ w, U w ∂μ) ≤ 1 := by
  let c := (1-q)/q
  have hc : 0≤c := div_nonneg (by linarith) hq.le
  dsimp only
  induction n with
  | zero => simp [forward]
  | succ n ih =>
    let f (w : Fin n → ℝ) := c+forward c (word n w) 0 n
    have mf : Measurable f :=
      ((measurable_forward_fin c n n).comp (measurable_const.prodMk measurable_id)).const_add c
    have hInd := ExcursionResidualWord.fresh_indep_prefix μ A hA hi n f mf
    have hf : (fun w => f (fun i : Fin n => A i w)) =
        (fun w => c+forward c (fun i => A i w) 0 n) := by
      funext w
      dsimp only [f]
      congr 1
      exact prefix_forward_congr c 0 _ _ n (fun j hj => by simp [word,hj])
    rw [hf] at hInd
    have hF : Integrable (fun w => c+forward c (fun i => A i w) 0 n) μ :=
      (integrable_const c).add ih.1
    change Integrable (fun w => A n w*(c+forward c (fun i => A i w) 0 n)) μ ∧
      (∫ w, A n w*(c+forward c (fun i => A i w) 0 n) ∂μ) ≤ 1
    refine ⟨hInd.integrable_mul (hIA n) hF,?_⟩
    change (∫ w, (A n * fun v => c+forward c (fun i => A i v) 0 n) w ∂μ) ≤ 1
    rw [hInd.integral_mul_eq_mul_integral (hIA n).aestronglyMeasurable hF.aestronglyMeasurable,
      hEq,integral_add (integrable_const c) ih.1]
    simp only [integral_const,probReal_univ,one_smul]
    calc
      _ ≤ q*(c+1) := mul_le_mul_of_nonneg_left (add_le_add_right ih.2 _) hq.le
      _ = 1 := by dsimp [c]; field_simp; ring

theorem centered_word_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (hn : ∀ i w, 0≤A i w) (hi : iIndepFun A μ)
    {q : ℝ} (hq : 0<q) (hq1 : q<1)
    (hIA : ∀ n, Integrable (A n) μ) (hEq : ∀ n, (∫ w, A n w ∂μ)=q)
    (n : ℕ) {a : ℝ} (ha : 0≤a) :
    let b := fun w => a*R ((1-q)/q) (fun j => A j w) n
    (∀ w, -a*n ≤ b w) ∧ Integrable (fun w => |b w|) μ ∧
      (∫ w, |b w| ∂μ) ≤ 2*a*n := by
  dsimp only
  let c := (1-q)/q
  have hc : 0≤c := div_nonneg (by linarith) hq.le
  let U (i : ℕ) (w : Ω) := forward c (fun j => A j w) 0 (i+1)
  have u0 : ∀ i w, 0≤forward c (fun j => A j w) 0 i := by
    intro i w
    induction i with
    | zero => simp [forward]
    | succ i ih => exact mul_nonneg (hn _ _) (add_nonneg hc ih)
  have hU (i : ℕ) := from_zero_mean μ A hA hn hi hq hq1 hIA hEq (i+1)
  have hiU (i : ℕ) : Integrable (fun w => 1+U i w) μ := (integrable_const 1).add (hU i).1
  have hI : Integrable (fun w => a*∑ i ∈ Finset.range n, (1+U i w)) μ :=
    (integrable_finsetSum _ (fun i _ => hiU i)).const_mul a
  have hDom (w : Ω) :
      |a*R c (fun j => A j w) n| ≤ a*∑ i ∈ Finset.range n, (1+U i w) := by
    rw [abs_mul,abs_of_nonneg ha]
    apply mul_le_mul_of_nonneg_left _ ha
    unfold R
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (u0 _ _),abs_one]; exact add_comm ..)
  have hMeas (i : ℕ) : Measurable (fun w => forward c (fun j => A j w) 0 i) := by
    induction i with
    | zero => exact measurable_const
    | succ i ih => exact (hA i).mul (ih.const_add c)
  have hRmeas : Measurable (fun w => a*R c (fun j => A j w) n) := by
    unfold R
    exact (Finset.measurable_sum _ fun i _ => (hMeas (i+1)).sub_const 1).const_mul a
  refine ⟨?_,?_,?_⟩
  · intro w
    have hi : (∑ i ∈ Finset.range n, (-1:ℝ)) ≤ R c (fun j => A j w) n := by
      apply Finset.sum_le_sum
      intro j _
      linarith [u0 (j+1) w]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_neg,mul_one] at hi
    have h := mul_le_mul_of_nonneg_left hi ha
    linarith
  · refine hI.mono' (continuous_abs.measurable.comp hRmeas).aestronglyMeasurable ?_
    exact ae_of_all _ fun w => by rw [Real.norm_eq_abs,abs_abs]; exact hDom w
  · calc
      _ ≤ ∫ w, a*∑ i ∈ Finset.range n, (1+U i w) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) hI (ae_of_all _ hDom)
      _ = a * ∑ i ∈ Finset.range n, (∫ w, (1+U i w) ∂μ) := by
        rw [integral_const_mul,integral_finsetSum _ (fun i _ => hiU i)]
      _ ≤ a*∑ _i ∈ Finset.range n, (2:ℝ) := by
        apply mul_le_mul_of_nonneg_left _ ha
        apply Finset.sum_le_sum
        intro i _
        rw [integral_add (integrable_const (1:ℝ)) (hU i).1]
        simp only [integral_const,probReal_univ,one_smul]
        linarith [(hU i).2]
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring


theorem centered_word_schedule (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (hn : ∀ i w, 0≤A i w) (hi : iIndepFun A μ)
    {q : ℝ} (hq : 0<q) (hq1 : q<1)
    (hIA : ∀ n, Integrable (A n) μ) (hEq : ∀ n, (∫ w, A n w ∂μ)=q)
    (N : ℝ → ℕ) (hN : ∀ᶠ a in 𝓝[>] (0:ℝ), N a ≤ RareBlockBudgets.block a)
    {d : ℝ} (hd : d<0) :
    let b := fun a w => a*R ((1-q)/q) (fun j => A j w) (N a)
    (∀ᶠ a in 𝓝[>] (0:ℝ), ∀ w, d≤b a w) ∧
      Tendsto (fun a : ℝ => ∫ w, min 1 |b a w| ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  dsimp only
  let B := RareBlockBudgets.block
  have hB := RareBlockBudgets.terminal
  constructor
  · have hh : ∀ᶠ a in 𝓝[>] (0:ℝ), a*(B a:ℝ)< -d :=
      hB (Iio_mem_nhds (by linarith : (0:ℝ)< -d))
    filter_upwards [hN,hh,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a hna hb ha w
    have ha0 : 0≤a := le_of_lt ha
    have H := (centered_word_bound μ A hA hn hi hq hq1 hIA hEq (N a) ha0).1 w
    have hb' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hna : (N a:ℝ)≤B a) ha0
    change a*(B a:ℝ)< -d at hb
    linarith
  · refine squeeze_zero' (g := fun a => 2*(a*(B a:ℝ)))
      (Eventually.of_forall fun a => integral_nonneg (fun _ => le_min zero_le_one (abs_nonneg _)))
      ?_ (by simpa only [mul_zero] using hB.const_mul 2)
    filter_upwards [hN,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a hna ha
    have ha0 : 0≤a := le_of_lt ha
    obtain ⟨_,hi',hb⟩ := centered_word_bound μ A hA hn hi hq hq1 hIA hEq (N a) ha0
    calc
      _ ≤ ∫ w, |a*R ((1-q)/q) (fun j => A j w) (N a)| ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => le_min zero_le_one (abs_nonneg _))
          hi' (ae_of_all _ fun _ => min_le_right ..)
      _ ≤ 2*a*(N a:ℝ) := hb
      _ ≤ _ := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hna) (by positivity)


end RareHeavyWordBounds
end
