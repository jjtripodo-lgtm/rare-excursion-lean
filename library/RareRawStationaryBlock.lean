module

public import ExcursionAffineDistribution
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology
open Filter
namespace RareRawStationaryBlock
noncomputable section

def Z (c : ℝ) (i : ℕ) (a : ℕ → ℝ) : ℝ :=
  c * (ExcursionPerpetuityAtRoot.perpetuity (fun j (b : ℕ → ℝ) => b j) (fun j => a (i+j)) - 1)

def block (c : ℝ) (i n : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (Z c (i+j) a - 1)

theorem measurable_Z (c : ℝ) (i : ℕ) : Measurable (Z c i) := by
  exact measurable_const.mul
    ((ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval (fun j => measurable_pi_apply (i+j)))).sub_const 1)

theorem measurable_block (c : ℝ) (i n : ℕ) : Measurable (block c i n) :=
  Finset.measurable_sum _ (fun j _ => (measurable_Z c (i+j)).sub_const 1)

theorem map_iid_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ n, Measurable (A n)) (hi : iIndepFun A μ)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ) (i : ℕ) :
    Measure.map (fun x j => A (i+j) x) μ = Measure.map (fun x j => A j x) μ := by
  have his : iIndepFun (fun j => A (i+j)) μ := hi.precomp (fun x y h => by omega)
  rw [his.map_fun_eq_infinitePi_map (fun j => hA (i+j)), hi.map_fun_eq_infinitePi_map hA]
  simp only [hd]

/-- True stationary deletion for unlabelled perpetuity candidate blocks:
removing the leftmost site from a block leaves the law of the shorter block. -/
theorem stationary_deletion {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ n, Measurable (A n)) (hi : iIndepFun A μ)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ) (c : ℝ) (i n : ℕ) :
    Measure.map (fun x => block c i n (fun j => A j x)) μ =
      Measure.map (fun x => block c 0 n (fun j => A j x)) μ := by
  have hf := measurable_block c 0 n
  have ha := Measurable.of_eval hA
  have has := Measurable.of_eval (fun j => hA (i+j))
  have hl : (block c 0 n ∘ (fun x j => A (i+j) x)) =
    fun x => block c i n (fun j => A j x) := by
    funext x
    simp only [Function.comp_apply, block, Z, Nat.zero_add, Nat.add_assoc]
  rw [← hl, ← Measure.map_map hf has, map_iid_shift A hA hi hd i, Measure.map_map hf ha]
  rfl

/-- The raw candidate at the right edge is independent of the genuine observed
multiplier word to its left, including when the word is later read in reverse. -/
theorem right_edge_independent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : ℕ → Ω → ℝ) (hA : ∀ n, Measurable (A n)) (hi : iIndepFun A μ)
    (c : ℝ) (n : ℕ) : IndepFun (fun x => Z c n (fun j => A j x))
      (fun x (j : Fin n) => A j x) μ := by
  let S : Set ℕ := {j | j < n}
  let U : Set ℕ := {j | n ≤ j}
  have hdis : Disjoint U S := by
    rw [Set.disjoint_left]
    exact fun j hj hjs => Nat.not_lt.mpr hj hjs
  have h := iIndepFun.indepFun_set U S hdis hi hA
  let f : (U → ℝ) → ℝ := fun z => Z c 0 (fun j => z ⟨n+j, (show n ≤ n+j by omega)⟩)
  let g : (S → ℝ) → (Fin n → ℝ) := fun z j => z ⟨j,j.isLt⟩
  have hf : Measurable f :=
    (measurable_Z c 0).comp (Measurable.of_eval (fun j => measurable_pi_apply (⟨n+j,(show n ≤ n+j by omega)⟩ : U)))
  have hg : Measurable g := Measurable.of_eval (fun j => measurable_pi_apply (⟨j,j.isLt⟩ : S))
  have hc := h.comp hf hg
  simpa [Function.comp_def,f,g,Z,Nat.zero_add] using hc

/-- Exact backward recurrence for the unlabelled IID raw block candidates in
every detector regime, using only first moment < 1 (not a moment root). -/
theorem backward_recurrence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : ℕ → Ω → ℝ) (hA : ∀ n, Measurable (A n)) (hi : iIndepFun A μ)
    (hpos : ∀ n x, 0 ≤ A n x) (r : ℝ≥0∞) (hr : r < 1)
    (hm : ∀ n, (∫⁻ x, ENNReal.ofReal (A n x) ∂μ) = r) (c : ℝ) (i : ℕ) :
    ∀ᵐ x ∂μ, Z c i (fun j => A j x) =
      A i x * (c+Z c (i+1) (fun j => A j x)) := by
  let B (j : ℕ) := A (i+j)
  let C (j : ℕ) := A (i+1+j)
  have hb := ExcursionPrefixAE.iid_perpetuity_converges μ B 1 (by norm_num) (by norm_num)
    (fun j => hA (i+j)) (fun j => hpos (i+j)) (hi.precomp (fun x y h => by omega)) r hr
    (fun j => by simpa [B] using hm (i+j))
  have hc := ExcursionPrefixAE.iid_perpetuity_converges μ C 1 (by norm_num) (by norm_num)
    (fun j => hA (i+1+j)) (fun j => hpos (i+1+j)) (hi.precomp (fun x y h => by omega)) r hr
    (fun j => by simpa [C] using hm (i+1+j))
  filter_upwards [hb,hc] with x hxb hxc
  have he (n : ℕ) : (∑ j ∈ Finset.range (n+1), ∏ k ∈ Finset.range j, B k x) =
      1 + A i x * ∑ j ∈ Finset.range n, ∏ k ∈ Finset.range j, C k x := by
    rw [Finset.sum_range_succ']
    have hBC (k : ℕ) : B (k+1) x = C k x := by
      simp only [B,C]
      rw [show i+(k+1)=i+1+k by omega]
    simp only [Finset.prod_range_succ', Finset.prod_range_zero, hBC,
      show B 0 x = A i x by simp [B], ← Finset.mul_sum, add_comm, mul_comm]
  have hs : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have H := hxb.comp hs
  have H' : Tendsto (fun n => 1 + A i x * ∑ j ∈ Finset.range n, ∏ k ∈ Finset.range j, C k x)
      atTop (𝓝 (1 + A i x * ∑' j, ∏ k ∈ Finset.range j, C k x)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hxc)
  have H'' := tendsto_nhds_unique H
    (show Tendsto (fun n => ∑ j ∈ Finset.range (n+1), ∏ k ∈ Finset.range j, B k x)
      atTop (𝓝 (1 + A i x * ∑' j, ∏ k ∈ Finset.range j, C k x)) from
      by simpa only [he] using H')
  unfold Z ExcursionPerpetuityAtRoot.perpetuity
  change c * ((∑' j, ∏ k ∈ Finset.range j, B k x)-1) =
      A i x *(c+c*((∑' j, ∏ k ∈ Finset.range j, C k x)-1))
  rw [H'']
  ring

/-- Actual first moment of the single-visit likelihood; no hidden conditioning. -/
theorem single_visit_mean_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ n, Measurable (A n)) (hi : iIndepFun A μ)
    (hpos : ∀ n x, 0 ≤ A n x) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hm : ∀ n, (∫⁻ x, ENNReal.ofReal (A n x) ∂μ) = ENNReal.ofReal q) (i : ℕ) :
    Integrable (fun x => Z ((1-q)/q) i (fun j => A j x)) μ ∧
      (∫ x, Z ((1-q)/q) i (fun j => A j x) ∂μ) = 1 := by
  let Q (n : ℕ) (x : Ω) := ∏ j ∈ Finset.range n, A (i+j) x
  have hQm (n : ℕ) : Measurable (Q n) :=
    Finset.measurable_prod _ (fun j _ => hA (i+j))
  have hQp (n : ℕ) (x : Ω) : 0 ≤ Q n x := Finset.prod_nonneg (fun j _ => hpos (i+j) x)
  have hM (n : ℕ) : (∫⁻ x, ENNReal.ofReal (Q n x) ∂μ) = ENNReal.ofReal q ^ n := by
    simpa [Q] using ExcursionPrefixAE.iid_prefix_moment μ (fun j => A (i+j)) 1 (by norm_num)
      (fun j => hA (i+j)) (fun j => hpos (i+j)) (hi.precomp (fun j k hjk => by omega))
      (ENNReal.ofReal q) (fun j => by simpa using hm (i+j)) n
  have hMr (n : ℕ) : (∫ x, Q n x ∂μ) = q^n := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hQp n)) (hQm n).aestronglyMeasurable,
      hM, ENNReal.toReal_pow, ENNReal.toReal_ofReal hq0.le]
  have hr : ENNReal.ofReal q < 1 := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (1:ℝ))).mpr hq1
  have hI := ExcursionSmallLp.integrable_small_rpow_tsum_geometric μ Q 1
    (by norm_num) (by norm_num) hQm hQp (ENNReal.ofReal q) hr (fun n => by simpa using (hM n).le)
  have hiS : Integrable (fun x => ∑' n, Q n x) μ := by simpa using hI
  have heS : (∫ x, ∑' n, Q n x ∂μ) = (1-q)⁻¹ := by
    rw [integral_tsum (fun n => (hQm n).aestronglyMeasurable), show (fun n => ∫ x, Q n x ∂μ) = (fun n => q^n) from funext hMr,
      tsum_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hq0.le])]
    simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hQp _ _), hM]
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne'
  change Integrable (fun x => ((1-q)/q) * ((∑' n, Q n x) - 1)) μ ∧
    (∫ x, ((1-q)/q) * ((∑' n, Q n x)-1) ∂μ)=1
  refine ⟨(hiS.sub (integrable_const 1)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub hiS (integrable_const 1), heS]
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  field_simp [(sub_pos.mpr hq1).ne', hq0.ne']
  ring

end
end RareRawStationaryBlock
