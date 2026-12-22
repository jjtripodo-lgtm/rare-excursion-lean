module

public import ExcursionWindowMeans
public import Mathlib.Data.List.OfFn

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace ExcursionLogWindows
open ExcursionNonlinearStationary ExcursionStationaryApproximation
theorem iter_prefix_eq_forced (A : ℕ → ℝ) (t y : ℝ) (n : ℕ) :
    iter t (List.ofFn (fun i : Fin n => A i)) y = RareExcursionComposition.forced A t y n := by
  induction n with
  | zero => simp [iter,RareExcursionComposition.forced]
  | succ n ih =>
    rw [List.ofFn_succ_last, iter_append]
    change step t (A n) (iter t (List.ofFn (fun i : Fin n => A i)) y) = _
    rw [ih]
    rfl
theorem pull_reverse (A : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    pull t n A = iter t (List.ofFn (fun i : Fin n => A (n-1-i))) 0 := by
  induction n generalizing A with
  | zero => simp [pull,iter]
  | succ n ih =>
    rw [List.ofFn_succ_last, iter_append, pull, ih]
    change step t (A 0) (iter t (List.ofFn (fun i : Fin n => A ((n-1-i)+1))) 0) =
      step t (A (n+1-1-n)) (iter t (List.ofFn (fun i : Fin n => A (n+1-1-i))) 0)
    rw [show n+1-1-n=0 by omega]
    congr 2
    apply congrArg List.ofFn
    funext i
    have hi := i.isLt
    congr 1
    omega
theorem log_block_iter {Ω : Type*} (A : ℕ → Ω → ℝ) (t : ℝ) (m r k : ℕ) (ω : Ω) :
    logStatistic t m (block A m r k ω) =
      Real.log (1+iter t (List.ofFn (fun i : Fin m => A (r+k*m+i) ω)) 0) := by
  unfold logStatistic
  rw [pull_reverse]
  congr 3
  apply congrArg List.ofFn
  funext i
  have hi : m-1-i.val < m := by have := i.isLt; omega
  simp only [dite_eq_left hi, block, blockAddress, Fin.val_rev]
  have hp := i.isLt
  congr 2
  omega
theorem actual_squeeze (A : ℕ → ℝ) (t y : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hy : 0 ≤ y) (ha : ∀ n, 0 ≤ A n) (j m : ℕ) :
    let L := List.ofFn (fun i : Fin m => A (j+1+i))
    Real.log (1+iter t L 0) ≤ Real.log (1+RareExcursionComposition.forced A t y (j+1+m)) ∧
    Real.log (1+RareExcursionComposition.forced A t y (j+1+m)) ≤ Real.log (1+iter t L 0) +
      (∏ i ∈ Finset.range (m+1), A (j+i)) := by
  dsimp
  let l := List.ofFn (fun i : Fin j => A i)
  let L := List.ofFn (fun i : Fin m => A (j+1+i))
  have hl : ∀ x ∈ l, 0 ≤ x := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact ha _
  have hL : ∀ x ∈ L, 0 ≤ x := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact ha _
  have hz : List.ofFn (fun i : Fin (j+1+m) => A i) = l++[A j]++L := by
    rw [List.ofFn_add, List.ofFn_succ_last]
    rfl
  have hprod : L.prod*A j = ∏ i ∈ Finset.range (m+1), A (j+i) := by
    rw [Finset.prod_range_succ']
    simp only [L,List.prod_ofFn,add_zero]
    congr 1
    rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => A (j+1+i)) m]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    omega
  rw [← iter_prefix_eq_forced, hz]
  obtain ⟨h1,h2,h3⟩ := squeeze t ht l L hl hL (A j) y (ha j) hy
  exact ⟨h1, by linarith⟩
theorem log_power {x y p : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hp : 0 < p) (hp1 : p ≤ 1) :
    Real.log (1+y)-Real.log (1+x) ≤ (2/p)*(y-x)^p := by
  let d := y-x
  have hd : 0 ≤ d := sub_nonneg.mpr hxy
  have hy := hx.trans hxy
  by_cases hd1 : d ≤ 1
  · have h1 := RareExcursionLogCoupling.log1p_control hy hx
    have h2 : d ≤ d^p := by
      rcases hd.eq_or_lt with hz | hpos
      · simp [← hz, Real.zero_rpow hp.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hd1 hp1
    have hp2 : 1 ≤ 2/p := (le_div_iff₀ hp).mpr (by linarith)
    calc
      _ ≤ |Real.log (1+y)-Real.log (1+x)| := le_abs_self _
      _ ≤ d := by simpa [d, abs_of_nonneg hd] using h1
      _ ≤ d^p := h2
      _ ≤ _ := by
        change d^p ≤ (2/p)*d^p
        simpa using mul_le_mul_of_nonneg_right hp2 (Real.rpow_nonneg hd p)
  · have hdg : 1 ≤ d := le_of_lt (lt_of_not_ge hd1)
    have hxp : 0 < 1+x := by linarith
    have hyp : 0 < 1+y := by linarith
    have hratio : (1+y)/(1+x) ≤ 2*d := by
      apply (div_le_iff₀ hxp).mpr
      dsimp [d] at hdg ⊢
      nlinarith [mul_nonneg hx (show 0 ≤ y-x by linarith)]
    rw [← Real.log_div hyp.ne' hxp.ne']
    calc
      _ ≤ Real.log (2*d) := Real.log_le_log (div_pos hyp hxp) hratio
      _ ≤ (2*d)^p/p := Real.log_le_rpow_div (by positivity) hp
      _ = 2^p*d^p/p := by rw [Real.mul_rpow (by norm_num) hd]
      _ ≤ 2*d^p/p := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hp1)
          (Real.rpow_nonneg hd p)) hp.le
      _ = _ := by change 2*d^p/p = (2/p)*d^p; ring
theorem actual_power_squeeze (A : ℕ → ℝ) (t y p : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hy : 0 ≤ y) (ha : ∀ n, 0 ≤ A n) (hp : 0 < p) (hp1 : p ≤ 1) (j m : ℕ) :
    let L := List.ofFn (fun i : Fin m => A (j+1+i))
    Real.log (1+iter t L 0) ≤ Real.log (1+RareExcursionComposition.forced A t y (j+1+m)) ∧
    Real.log (1+RareExcursionComposition.forced A t y (j+1+m)) ≤ Real.log (1+iter t L 0) +
      (2/p)*(∏ i ∈ Finset.range (m+1), (A (j+i))^p) := by
  dsimp
  let l := List.ofFn (fun i : Fin j => A i)
  let L := List.ofFn (fun i : Fin m => A (j+1+i))
  have hl : ∀ x ∈ l, 0 ≤ x := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact ha _
  have hL : ∀ x ∈ L, 0 ≤ x := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact ha _
  have hz : List.ofFn (fun i : Fin (j+1+m) => A i) = l++[A j]++L := by
    rw [List.ofFn_add, List.ofFn_succ_last]
    rfl
  have hprod : L.prod*A j = ∏ i ∈ Finset.range (m+1), A (j+i) := by
    rw [Finset.prod_range_succ']
    simp only [L,List.prod_ofFn,add_zero]
    congr 1
    rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => A (j+1+i)) m]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    omega
  rw [← iter_prefix_eq_forced, hz]
  obtain ⟨h1,h2,_⟩ := squeeze t ht l L hl hL (A j) y (ha j) hy
  have hs := iter_mono t ht L hL 0 (A j) le_rfl (ha j)
  have hx := iter_nonneg t ht.1 L hL 0 le_rfl
  have hpw := log_power hx hs hp hp1
  have hc := finite_contraction t L (A j) 0 ht hL (ha j) le_rfl
  rw [sub_zero, abs_of_nonneg (ha j), abs_of_nonneg (sub_nonneg.mpr hs)] at hc
  have hb := Real.rpow_le_rpow (sub_nonneg.mpr hs) hc hp.le
  rw [hprod, ← Real.finsetProd_rpow _ _ (fun i _ => ha _) p] at hb
  have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2/p by positivity)
  exact ⟨h1,by linarith⟩
noncomputable def avg (f : ℕ → ℝ) (n : ℕ) : ℝ := (∑ j ∈ Finset.range n, f j) / n
theorem shifted_sum_tendsto (f : ℕ → ℝ) (s : ℕ) (L : ℝ)
    (h : Tendsto (avg f) atTop (𝓝 L)) (c : ℝ) :
    Tendsto (fun n : ℕ => (c + ∑ j ∈ Finset.range n, f j) / ((s+n:ℕ):ℝ)) atTop (𝓝 L) := by
  have hq : Tendsto (fun n : ℕ => (n:ℝ) / ((s+n:ℕ):ℝ)) atTop (𝓝 1) := by
    simpa [Nat.cast_add, add_comm] using
      (tendsto_add_mul_div_add_mul_atTop_nhds (0:ℝ) (s:ℝ) (1:ℝ)
        (show (1:ℝ) ≠ 0 by norm_num))
  have hc : Tendsto (fun n : ℕ => c / ((s+n:ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat c).comp (by
      simpa [Nat.add_comm] using tendsto_add_atTop_nat s)
  have ht := hc.add (h.mul hq)
  simp only [zero_add,mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have h0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  dsimp [avg]
  rw [add_div,div_mul_div_comm,mul_comm (n:ℝ),mul_div_mul_right _ _ h0]
theorem avg_squeeze_limits (u : ℕ → ℝ) (l e : ℕ → ℕ → ℝ)
    (a b : ℕ → ℝ) (L : ℝ) (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 0))
    (hl : ∀ m > 0, Tendsto (avg (l m)) atTop (𝓝 (a m)))
    (he : ∀ m > 0, Tendsto (avg (e m)) atTop (𝓝 (b m)))
    (hs : ∀ m > 0, ∀ j, l m j ≤ u (j+1+m) ∧ u (j+1+m) ≤ l m j + e m j) :
    Tendsto (avg u) atTop (𝓝 L) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hba := ha.add hb
  simp only [add_zero] at hba
  obtain ⟨N1,hN1⟩ := Metric.tendsto_atTop.mp ha (ε/2) (by linarith)
  obtain ⟨N2,hN2⟩ := Metric.tendsto_atTop.mp hba (ε/2) (by linarith)
  let m := max N1 N2 + 1
  have hm : 0 < m := Nat.succ_pos _
  have h1 := hN1 m (by dsimp [m]; omega)
  have h2 := hN2 m (by dsimp [m]; omega)
  let c := ∑ j ∈ Finset.range (m+1), u j
  have hsum : Tendsto (avg (fun j => l m j + e m j)) atTop (𝓝 (a m+b m)) := by
    have h := (hl m hm).add (he m hm)
    change Tendsto (fun n => (∑ j ∈ Finset.range n, (l m j + e m j)) / (n:ℝ)) atTop _
    simp_rw [Finset.sum_add_distrib,add_div]
    exact h
  have lo := shifted_sum_tendsto (l m) (m+1) (a m) (hl m hm) c
  have up := shifted_sum_tendsto (fun j => l m j + e m j) (m+1) (a m+b m) hsum c
  obtain ⟨N3,hN3⟩ := Metric.tendsto_atTop.mp lo (ε/2) (by linarith)
  obtain ⟨N4,hN4⟩ := Metric.tendsto_atTop.mp up (ε/2) (by linarith)
  refine ⟨max N3 N4 + (m+1), fun n hn => ?_⟩
  let j := n-(m+1)
  have hnj : (m+1)+j=n := by dsimp [j]; omega
  have h3 := hN3 j (by dsimp [j]; omega)
  have h4 := hN4 j (by dsimp [j]; omega)
  have hlow : (c + ∑ i ∈ Finset.range j, l m i) / ((m+1+j:ℕ):ℝ) ≤ avg u n := by
    rw [← hnj, avg, Finset.sum_range_add]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply add_le_add_right
    exact Finset.sum_le_sum (fun i _ => by simpa only [show m+1+i=i+1+m by omega] using (hs m hm i).1)
  have hhigh : avg u n ≤ (c + ∑ i ∈ Finset.range j, (l m i+e m i)) / ((m+1+j:ℕ):ℝ) := by
    rw [← hnj, avg, Finset.sum_range_add]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply add_le_add_right
    exact Finset.sum_le_sum (fun i _ => by simpa only [show m+1+i=i+1+m by omega] using (hs m hm i).2)
  rw [Real.dist_eq, abs_lt] at h1 h2 h3 h4 ⊢
  exact ⟨by linarith [h1.1,h3.1], by linarith [h2.2,h4.2]⟩
theorem ae_forced_average {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i))
    (ha : ∀ i ω, 0 ≤ A i ω) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hLog : ∀ i, Integrable (fun ω => Real.log (1+A i ω)) μ)
    {p a t y : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hInt : ∀ i, Integrable (fun ω => A i ω ^ p) μ)
    (hMean : ∀ i, ∫ ω, A i ω ^ p ∂μ = a)
    (ht : t ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => RareExcursionLogCoupling.logS (fun i => A i ω) t y n / n)
      atTop (𝓝 (∫ ω, Real.log (1+limit t (fun i => A i ω)) ∂μ)) := by
  let B : ℕ → Ω → ℝ := fun i ω => A i ω ^ p
  have hb (i : ℕ) : Measurable (B i) := (hA i).pow_const p
  have hbi : iIndepFun B μ := hi.comp (fun _ x => x^p) (fun _ => measurable_id.pow_const p)
  have hbd (i : ℕ) : Measure.map (B i) μ = Measure.map (B 0) μ := by
    change Measure.map ((fun x : ℝ => x^p) ∘ A i) μ = Measure.map ((fun x : ℝ => x^p) ∘ A 0) μ
    have hPow : Measurable (fun x : ℝ => x^p) := measurable_id.pow_const p
    rw [← Measure.map_map hPow (hA i), ← Measure.map_map hPow (hA 0), hd i]
  let A' (i : ℕ) (ω : Ω) := A (i+1) ω
  have hA'i : iIndepFun A' μ := hi.precomp (fun _ _ h => by omega)
  have hA'd : ∀ i, Measure.map (A' i) μ = Measure.map (A' 0) μ :=
    fun i => (hd (i+1)).trans (hd 1).symm
  let α (m : ℕ) := ∫ ω, Real.log (1+pull t m (fun i => A i ω)) ∂μ
  have hlow (m : ℕ) :
      ∀ᵐ ω ∂μ, 0 < m → Tendsto (avg (fun j => logStatistic t m (block A m (j+1) 0 ω)))
        atTop (𝓝 (α m)) := by
    by_cases h : 0 < m
    · have H := sliding_log_average_ae μ A' (fun i => hA (i+1)) (fun i => ha (i+1))
        hA'i hA'd (fun i => hLog (i+1)) ht h
      have hstep (j : ℕ) (ω : Ω) : block A' m j 0 ω = block A m (j+1) 0 ω := by
        funext i
        change A (blockAddress m j 0 i + 1) ω = A (blockAddress m (j+1) 0 i) ω
        have he : blockAddress m j 0 i + 1 = blockAddress m (j+1) 0 i := by
          simp [blockAddress]; omega
        rw [he]
      filter_upwards [H] with ω hw _
      simp only [hstep, expected_reverse_block μ A hA hi hd t m 1] at hw
      exact hw
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  have hup (m : ℕ) :
      ∀ᵐ ω ∂μ, Tendsto (avg (fun j => (2/p) * ∏ i ∈ Finset.range (m+1), B (j+i) ω))
        atTop (𝓝 ((2/p)*a^(m+1))) := by
    filter_upwards [sliding_prod_average_ae μ B hb (fun i ω => Real.rpow_nonneg (ha i ω) _)
      hbi ha0 hbd hInt hMean (Nat.succ_pos m)] with ω hw
    have hh := hw.const_mul (2/p)
    change Tendsto (fun n => (∑ j ∈ Finset.range n, (2/p) * ∏ i ∈ Finset.range (m+1), B (j+i) ω) / (n:ℝ)) atTop _
    simp_rw [← Finset.mul_sum, mul_div_assoc]
    exact hh
  filter_upwards [ae_all_iff.mpr hlow, ae_all_iff.mpr hup] with ω hloPath herrPath
  apply avg_squeeze_limits
    (fun j => Real.log (1+RareExcursionComposition.forced (fun i => A i ω) t y j))
    (fun m j => logStatistic t m (block A m (j+1) 0 ω))
    (fun m j => (2/p)*∏ i ∈ Finset.range (m+1), B (j+i) ω)
    α (fun m => (2/p)*a^(m+1))
  · exact expected_windows_tendsto μ A hA ha (hLog 0) ht
  · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).comp
      (tendsto_add_atTop_nat 1)).const_mul (2/p)
  · exact hloPath
  · exact fun m _ => herrPath m
  · intro m _ j
    rw [log_block_iter]
    simpa [B] using actual_power_squeeze (fun i => A i ω) t y p ht hy (fun i => ha i ω) hp hp1 j m
end ExcursionLogWindows
