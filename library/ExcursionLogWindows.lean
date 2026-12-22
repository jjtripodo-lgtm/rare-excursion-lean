module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import RareExcursionLogCoupling
public import ExcursionNonlinearStationary
public import Mathlib.Probability.Independence.Integration

@[expose] public section

open MeasureTheory ProbabilityTheory Set
namespace ExcursionLogWindows
open ExcursionNonlinearStationary
def blockAddress (m r k : ℕ) (i : Fin m) : ℕ := r+k*m+i
def block {Ω : Type*} (A : ℕ → Ω → ℝ) (m r k : ℕ) (ω : Ω) (i : Fin m) : ℝ :=
  A (blockAddress m r k i) ω
theorem block_injective (m r k : ℕ) : Function.Injective (blockAddress m r k) := by
  intro i j h
  apply Fin.ext
  dsimp [blockAddress] at h
  omega
theorem block_ranges_disjoint (m r k l : ℕ) (hne : k ≠ l) :
    Disjoint (range (blockAddress m r k)) (range (blockAddress m r l)) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have hi := i.isLt
  have hj' := j.isLt
  dsimp [blockAddress] at hj
  rcases lt_or_gt_of_ne hne with h | h
  · have hstep : (k+1)*m ≤ l*m := Nat.mul_le_mul_right m h
    rw [Nat.add_mul, one_mul] at hstep
    omega
  · have hstep : (l+1)*m ≤ k*m := Nat.mul_le_mul_right m h
    rw [Nat.add_mul, one_mul] at hstep
    omega
theorem block_pair_indep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (hi : iIndepFun A μ)
    (m r k l : ℕ) (hne : k ≠ l) :
    IndepFun (block A m r k) (block A m r l) μ := by
  let S := range (blockAddress m r k)
  let T := range (blockAddress m r l)
  have h := iIndepFun.indepFun_set S T (block_ranges_disjoint m r k l hne) hi hA
  let f (a : S → ℝ) (i : Fin m) := a ⟨blockAddress m r k i, ⟨i,rfl⟩⟩
  let g (a : T → ℝ) (i : Fin m) := a ⟨blockAddress m r l i, ⟨i,rfl⟩⟩
  have hf : Measurable f := Measurable.of_eval (fun i => measurable_pi_apply _)
  have hg : Measurable g := Measurable.of_eval (fun i => measurable_pi_apply _)
  exact h.comp hf hg
theorem block_map {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ) (m r k : ℕ) :
    Measure.map (block A m r k) μ = Measure.pi (fun _ : Fin m => Measure.map (A 0) μ) := by
  unfold block
  rw [iIndepFun.map_fun_eq_pi_map (fun i => (hA (blockAddress m r k i)).aemeasurable)
    (hi.precomp (block_injective m r k))]
  simp only [hd]
theorem block_stat {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (m r : ℕ) (P : (Fin m → ℝ) → ℝ) (hP : Measurable P) :
    (∀ k l, k ≠ l → IndepFun (P ∘ block A m r k) (P ∘ block A m r l) μ) ∧
    (∀ k, Measure.map (P ∘ block A m r k) μ =
      Measure.map (P ∘ block A m r 0) μ) := by
  constructor
  · intro k l hne
    exact (block_pair_indep μ A hA hi m r k l hne).comp hP hP
  · intro k
    have he (k : ℕ) : Measurable (block A m r k) := Measurable.of_eval (fun i => hA _)
    rw [← Measure.map_map hP (he k), ← Measure.map_map hP (he 0),
      block_map μ A hA hi hd, block_map μ A hA hi hd]
noncomputable def logStatistic (t : ℝ) (m : ℕ) (v : Fin m → ℝ) : ℝ :=
  Real.log (1 + pull t m (fun i => if h : i<m then v (Fin.rev ⟨i,h⟩) else 0))
theorem logStatistic_meas (t : ℝ) (m : ℕ) : Measurable (logStatistic t m) := by
  apply Real.measurable_log.comp
  refine measurable_const.add (pull_measurable _ _ (fun i => ?_) _)
  by_cases hi : i<m
  · simpa only [dite_eq_left hi] using
      (measurable_pi_apply (Fin.rev (⟨i,hi⟩ : Fin m)))
  · simpa only [dite_eq_right hi] using (measurable_const : Measurable (fun _ : Fin m → ℝ => (0:ℝ)))
theorem actual_log_windows_iid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (t : ℝ) (m r : ℕ) :
    (∀ k l, k ≠ l → IndepFun (logStatistic t m ∘ block A m r k)
      (logStatistic t m ∘ block A m r l) μ) ∧
    (∀ k, Measure.map (logStatistic t m ∘ block A m r k) μ =
      Measure.map (logStatistic t m ∘ block A m r 0) μ) :=
  block_stat μ A hA hi hd m r _ (logStatistic_meas t m)
open ExcursionStationaryApproximation
theorem iter_nonneg (t : ℝ) (ht : 0 ≤ t) (l : List ℝ) (hl : ∀ a ∈ l, 0 ≤ a)
    (x : ℝ) (hx : 0 ≤ x) : 0 ≤ iter t l x := by
  induction l generalizing x with
  | nil => exact hx
  | cons a l ih =>
    exact ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) _
      (step_nonneg ht (hl a (by simp)) hx)
theorem iter_mono (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (l : List ℝ) (hl : ∀ a ∈ l, 0 ≤ a)
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : iter t l x ≤ iter t l y := by
  induction l generalizing x y with
  | nil => exact hxy
  | cons a l ih =>
    have ha := hl a (by simp)
    exact ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) _ _
      (step_nonneg ht.1 ha hx) (step_mono_nonneg ht.2 ha hx hxy)
theorem iter_append (t : ℝ) (l L : List ℝ) (x : ℝ) :
    iter t (l++L) x = iter t L (iter t l x) := by
  simp [iter,List.foldl_append]
theorem squeeze (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (l L : List ℝ)
    (hl : ∀ a ∈ l, 0 ≤ a) (hL : ∀ a ∈ L, 0 ≤ a)
    (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    Real.log (1 + iter t L 0) ≤ Real.log (1 + iter t (l++[a]++L) x) ∧
    Real.log (1 + iter t (l++[a]++L) x) ≤ Real.log (1 + iter t L a) ∧
    Real.log (1 + iter t L a) - Real.log (1 + iter t L 0) ≤ L.prod*a := by
  have hp := iter_nonneg t ht.1 l hl x hx
  have hs := step_nonneg ht.1 ha hp
  have hup : step t a (iter t l x) ≤ a := by
    unfold step
    exact (div_le_iff₀ (by linarith)).2
      (mul_le_mul_of_nonneg_left (add_le_add_left ht.2 _) ha)
  simp only [iter_append]
  change Real.log (1+iter t L 0) ≤ Real.log (1+iter t L (step t a (iter t l x))) ∧
    Real.log (1+iter t L (step t a (iter t l x))) ≤ Real.log (1+iter t L a) ∧ _
  have h0 := iter_nonneg t ht.1 L hL 0 le_rfl
  have h1 := iter_nonneg t ht.1 L hL _ hs
  have h2 := iter_nonneg t ht.1 L hL a ha
  have h01 := iter_mono t ht L hL 0 _ le_rfl hs
  have h12 := iter_mono t ht L hL _ _ hs hup
  refine ⟨Real.log_le_log (by linarith) (by linarith), Real.log_le_log (by linarith) (by linarith),?_⟩
  have hm := RareExcursionLogCoupling.log1p_control h2 h0
  have hc := finite_contraction t L a 0 ht hL ha le_rfl
  rw [sub_zero, abs_of_nonneg ha] at hc
  exact (le_abs_self _).trans (hm.trans hc)
open Filter
open scoped Topology
theorem expected_windows_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i ω, 0 ≤ A i ω)
    (hI : Integrable (fun ω => Real.log (1 + A 0 ω)) μ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => ∫ ω, Real.log (1 + pull t n (fun i => A i ω)) ∂μ) atTop
      (𝓝 (∫ ω, Real.log (1 + limit t (fun i => A i ω)) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => Real.log (1+A 0 ω)) ?_ hI ?_ ?_
  · intro n
    exact (Real.measurable_log.comp (measurable_const.add
      (pull_measurable t A hA n))).aestronglyMeasurable
  · intro n
    exact Eventually.of_forall fun ω => by
      have h0 := pull_nonneg ht.1 n _ (fun i => ha i ω)
      have h1 := pull_le_head ht n _ (fun i => ha i ω)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
      exact Real.log_le_log (by linarith) (by linarith)
  · exact Eventually.of_forall fun ω => by
      have h0 := limit_nonneg ht _ (fun i => ha i ω)
      have hc : ContinuousAt (fun x : ℝ => Real.log (1+x)) (limit t (fun i => A i ω)) :=
        (Real.continuousAt_log (by linarith)).comp (continuousAt_const.add continuousAt_id)
      exact hc.tendsto.comp (pull_tendsto ht _ (fun i => ha i ω))
theorem sum_block_split (f : ℕ → ℝ) (m n : ℕ) :
    (∑ i ∈ Finset.range (n*m), f i) =
      ∑ r ∈ Finset.range m, ∑ k ∈ Finset.range n, f (k*m+r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib]

theorem multiples_average (f : ℕ → ℝ) {m : ℕ} (hm : 0 < m) (L : ℝ)
    (h : ∀ r < m, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, f (k*m+r)) / n)
      atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range (n*m), f i) / (n*m:ℕ)) atTop (𝓝 L) := by
  have hsum := tendsto_finsetSum (Finset.range m) (fun r hr => h r (Finset.mem_range.mp hr))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hh := hsum.div_const (m:ℝ)
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hh' : (fun n : ℕ => (∑ r ∈ Finset.range m,
      (∑ k ∈ Finset.range n, f (k*m+r)) / n) / (m:ℝ)) =
      (fun n : ℕ => (∑ i ∈ Finset.range (n*m), f i) / (n*m:ℕ)) := by
    funext n
    rw [← Finset.sum_div, sum_block_split, Nat.cast_mul, div_div]
  simp only [hh', mul_div_cancel_left₀ L hm0] at hh
  exact hh
theorem full_average (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {m : ℕ} (hm : 0 < m) (L : ℝ)
    (h : ∀ r < m, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, f (k*m+r)) / n)
      atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f i) / (n:ℝ)) atTop (𝓝 L) := by
  let T : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, f i
  let lo : ℕ → ℕ := fun n => n/m*m
  let hi : ℕ → ℕ := fun n => (n/m+1)*m
  have hmono : Monotone T := fun i j hij =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (fun a _ _ => hf a)
  have hm0 := hm.ne'
  have hlo (n : ℕ) : lo n ≤ n := by
    dsimp [lo]
    have hq := Nat.mod_add_div n m
    rw [mul_comm m (n/m)] at hq
    omega
  have hhi (n : ℕ) : n ≤ hi n := by
    dsimp [hi]
    rw [Nat.add_mul, one_mul]
    have h := Nat.mod_lt n hm
    have hq := Nat.mod_add_div n m
    rw [mul_comm m (n/m)] at hq
    omega
  have hev : ∀ᶠ n : ℕ in atTop, m ≤ n := eventually_ge_atTop m
  have hlowRatio : Tendsto (fun n : ℕ => (lo n : ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    have r := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_mod_div_atTop_nhds_zero_nat hm)
    simp only [sub_zero] at r
    apply r.congr'
    filter_upwards [hev] with n hn
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hm hn).ne'
    have he : (lo n : ℝ) = (n:ℝ) - ((n%m:ℕ):ℝ) := by
      have hq : lo n + n % m = n := by
        simpa [lo, add_comm, mul_comm] using Nat.mod_add_div n m
      exact eq_sub_of_add_eq (by exact_mod_cast hq)
    rw [he,sub_div,div_self hn0]
  have hhighRatio : Tendsto (fun n : ℕ => (hi n : ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    have r := hlowRatio.add (tendsto_const_div_atTop_nhds_zero_nat (m:ℝ))
    simp only [add_zero] at r
    apply r.congr'
    exact Eventually.of_forall fun n => by simp [hi, lo, Nat.add_mul, add_div]
  have hr := Nat.tendsto_div_const_atTop hm0
  have hbase := multiples_average f hm L h
  have hlow : Tendsto (fun n : ℕ => T (lo n)/(n:ℝ)) atTop (𝓝 L) := by
    have ht := (hbase.comp hr).mul hlowRatio
    simp only [mul_one] at ht
    apply ht.congr'
    filter_upwards [hev] with n hn
    have hh : (lo n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (Nat.div_pos hn hm) hm)
    change (T (lo n) / (lo n:ℝ)) * ((lo n:ℝ)/(n:ℝ)) = _
    rw [div_mul_div_comm, mul_comm _ (n:ℝ), mul_div_mul_right _ _ hh]
  have hhigh : Tendsto (fun n : ℕ => T (hi n)/(n:ℝ)) atTop (𝓝 L) := by
    have ht := (hbase.comp ((tendsto_add_atTop_nat 1).comp hr)).mul hhighRatio
    simp only [mul_one] at ht
    apply ht.congr'
    exact Eventually.of_forall fun n => by
      have hh : (hi n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) hm)
      change (T (hi n) / (hi n:ℝ)) * ((hi n:ℝ)/(n:ℝ)) = _
      rw [div_mul_div_comm, mul_comm _ (n:ℝ), mul_div_mul_right _ _ hh]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
    (fun n => div_le_div_of_nonneg_right (hmono (hlo n)) (Nat.cast_nonneg n))
    (fun n => div_le_div_of_nonneg_right (hmono (hhi n)) (Nat.cast_nonneg n))
theorem sliding_log_average_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i ω, 0 ≤ A i ω)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hI : ∀ i, Integrable (fun ω => Real.log (1+A i ω)) μ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {m : ℕ} (hm : 0 < m) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n,
      logStatistic t m (block A m j 0 ω)) / n) atTop
      (𝓝 (∫ ω, logStatistic t m (block A m 0 0 ω) ∂μ)) := by
  let Y (r k : ℕ) (ω : Ω) := logStatistic t m (block A m r k ω)
  have hy (r k : ℕ) : Measurable (Y r k) :=
    (logStatistic_meas t m).comp (Measurable.of_eval (fun _ => hA _))
  have hf (r k : ℕ) (ω : Ω) :
      0 ≤ Y r k ω ∧ Y r k ω ≤ Real.log (1+A (blockAddress m r k (Fin.rev ⟨0,hm⟩)) ω) := by
    let seq (i : ℕ) := if ht : i<m then block A m r k ω (Fin.rev ⟨i,ht⟩) else 0
    have hs (i : ℕ) : 0 ≤ seq i := by
      unfold seq
      split
      · exact ha _ _
      · exact le_rfl
    have h0 := pull_nonneg ht.1 m seq hs
    have h1 := pull_le_head ht m seq hs
    change 0 ≤ Real.log (1+pull t m seq) ∧ _
    refine ⟨Real.log_nonneg (by linarith), ?_⟩
    apply Real.log_le_log (by linarith)
    have he : seq 0 = A (blockAddress m r k (Fin.rev ⟨0,hm⟩)) ω := by simp [seq,hm,block]
    rw [he] at h1
    linarith
  have hY (r k : ℕ) : Integrable (Y r k) μ :=
    (hI (blockAddress m r k (Fin.rev ⟨0,hm⟩))).mono' (hy r k).aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs, abs_of_nonneg (hf r k ω).1] using (hf r k ω).2)
  have hmap (r k : ℕ) : Measure.map (Y r k) μ =
      Measure.map (logStatistic t m) (Measure.pi (fun _ : Fin m => Measure.map (A 0) μ)) := by
    change Measure.map (logStatistic t m ∘ block A m r k) μ = _
    have hmk : Measurable (block A m r k) := Measurable.of_eval (fun _ => hA _)
    rw [← Measure.map_map (logStatistic_meas t m) hmk, block_map μ A hA hi hd]
  have hmean (r : ℕ) : (∫ ω, Y r 0 ω ∂μ) = ∫ ω, Y 0 0 ω ∂μ := by
    exact (show IdentDistrib (Y r 0) (Y 0 0) μ μ from
      ⟨(hy r 0).aemeasurable, (hy 0 0).aemeasurable, (hmap r 0).trans (hmap 0 0).symm⟩).integral_eq
  have hLaw (r : ℕ) : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, Y r k ω)/n) atTop (𝓝 (∫ ω, Y r 0 ω ∂μ)) := by
    have hb := actual_log_windows_iid μ A hA hi hd t m r
    exact strong_law_ae_real (Y r) (hY r 0) hb.1 (fun k => ⟨(hy r k).aemeasurable,
      (hy r 0).aemeasurable, hb.2 k⟩)
  filter_upwards [ae_all_iff.mpr hLaw] with ω hω
  apply full_average _ (fun j => (hf j 0 ω).1) hm
  intro r _
  rw [← hmean r]
  have hsame (k : ℕ) : Y r k ω = Y (k*m+r) 0 ω := by
    unfold Y
    congr 1
    funext i
    simp [block,blockAddress,add_comm r (k*m)]
  simpa only [← hsame] using hω r
theorem sliding_stat_average_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i))
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    {m : ℕ} (hm : 0 < m) (P : (Fin m → ℝ) → ℝ) (hP : Measurable P)
    (hPnonneg : ∀ z, 0 ≤ P z)
    (hI : ∀ r k, Integrable (P ∘ block A m r k) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n,
      P (block A m j 0 ω)) / n) atTop
      (𝓝 (∫ ω, P (block A m 0 0 ω) ∂μ)) := by
  let Y (r k : ℕ) (ω : Ω) := P (block A m r k ω)
  have hy (r k : ℕ) : Measurable (Y r k) :=
    hP.comp (Measurable.of_eval (fun _ => hA _))
  have hmap (r k : ℕ) : Measure.map (Y r k) μ =
      Measure.map (P) (Measure.pi (fun _ : Fin m => Measure.map (A 0) μ)) := by
    change Measure.map (P ∘ block A m r k) μ = _
    have hmk : Measurable (block A m r k) := Measurable.of_eval (fun _ => hA _)
    rw [← Measure.map_map hP hmk, block_map μ A hA hi hd]
  have hmean (r : ℕ) : (∫ ω, Y r 0 ω ∂μ) = ∫ ω, Y 0 0 ω ∂μ := by
    exact (show IdentDistrib (Y r 0) (Y 0 0) μ μ from
      ⟨(hy r 0).aemeasurable, (hy 0 0).aemeasurable, (hmap r 0).trans (hmap 0 0).symm⟩).integral_eq
  have hLaw (r : ℕ) : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, Y r k ω)/n) atTop (𝓝 (∫ ω, Y r 0 ω ∂μ)) := by
    have hb := block_stat μ A hA hi hd m r P hP
    exact strong_law_ae_real (Y r) (hI _ _ ) hb.1 (fun k => ⟨(hy r k).aemeasurable,
      (hy r 0).aemeasurable, hb.2 k⟩)
  filter_upwards [ae_all_iff.mpr hLaw] with ω hω
  apply full_average _ (fun j => (hPnonneg _ )) hm
  intro r _
  rw [← hmean r]
  have hsame (k : ℕ) : Y r k ω = Y (k*m+r) 0 ω := by
    unfold Y
    congr 1
    funext i
    simp [block,blockAddress,add_comm r (k*m)]
  change Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, Y (k*m+r) 0 ω) / n) atTop _
  simpa only [← hsame] using hω r
theorem sliding_prod_average_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i ω, 0 ≤ A i ω)
    (hi : iIndepFun A μ) {a : ℝ} (han : 0 ≤ a)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hInt : ∀ i, Integrable (A i) μ) (hMean : ∀ i, ∫ ω, A i ω ∂μ = a)
    {m : ℕ} (hm : 0 < m) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n,
      ∏ i ∈ Finset.range m, A (j+i) ω) / n) atTop (𝓝 (a^m)) := by
  classical
  let P (z : Fin m → ℝ) := ∏ i, max 0 (z i)
  have hP : Measurable P := Finset.measurable_prod _ (fun _ _ => measurable_const.max (measurable_pi_apply _))
  have hPn : ∀ z, 0 ≤ P z := fun _ => Finset.prod_nonneg (fun _ _ => le_max_left _ _)
  have hprod (r k : ℕ) :
      (∫⁻ ω, ENNReal.ofReal (P (block A m r k ω)) ∂μ) = ENNReal.ofReal (a^m) := by
    simp only [P, block, max_eq_right (ha _ _),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => ha _ _)]
    have hi' : iIndepFun (fun i ω => ENNReal.ofReal (A i ω)) μ :=
      hi.comp _ (fun _ => measurable_id.ennreal_ofReal)
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _
      (hi'.precomp (block_injective m r k))
      (fun i => (hA (blockAddress m r k i)).ennreal_ofReal)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hInt _) (Eventually.of_forall (ha _)), hMean]
    simp [ENNReal.ofReal_pow han]
  have hPint (r k : ℕ) : Integrable (P ∘ block A m r k) μ := by
    refine ⟨(hP.comp (Measurable.of_eval (fun _ => hA _))).aestronglyMeasurable, ?_⟩
    change HasFiniteIntegral (fun ω => P (block A m r k ω)) μ
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun ω => hPn _))]
    exact lt_of_eq_of_lt (hprod r k) ENNReal.ofReal_lt_top
  have hcomp := sliding_stat_average_ae μ A hA hi hd hm P hP hPn hPint
  have he := ofReal_integral_eq_lintegral_ofReal (hPint 0 0) (Eventually.of_forall fun ω => hPn _)
  change ENNReal.ofReal (∫ ω, P (block A m 0 0 ω) ∂μ) =
    ∫⁻ ω, ENNReal.ofReal (P (block A m 0 0 ω)) ∂μ at he
  rw [hprod 0 0] at he
  have he' : (∫ ω, P (block A m 0 0 ω) ∂μ) = a^m :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun _ => hPn _)) (pow_nonneg han _)).mp he
  rw [he'] at hcomp
  have hpoint (j : ℕ) (ω : Ω) :
      P (block A m j 0 ω) = ∏ i ∈ Finset.range m, A (j+i) ω := by
    simp only [P, block, blockAddress, zero_mul, add_zero, max_eq_right (ha _ _)]
    exact Fin.prod_univ_eq_prod_range (fun i : ℕ => A (j+i) ω) m
  simpa only [hpoint] using hcomp
end ExcursionLogWindows
