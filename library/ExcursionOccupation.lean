module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace ExcursionOccupation
variable {Ω : Type*} [MeasurableSpace Ω]
def pos (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range n, X i ω
def future (X : ℕ → Ω → ℝ) (j k : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range k, X (j+i) ω
def entry (X : ℕ → Ω → ℝ) (b : ℝ) (j : ℕ) : Set Ω :=
  {ω | pos X j ω ∈ Icc b (b+1) ∧ ∀ i < j, pos X i ω ∉ Icc b (b+1)}
def short (X : ℕ → Ω → ℝ) (j k : ℕ) : Set Ω := {ω | future X j k ω ≤ 1}
@[instance_reducible] def observed (X : ℕ → Ω → ℝ) (I : Set ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ I, (inferInstance : MeasurableSpace ℝ).comap (X i)
theorem observed_le (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (I : Set ℕ) :
    observed X I ≤ (inferInstance : MeasurableSpace Ω) := by
  exact iSup_le fun i => iSup_le fun _ => (hX i).comap_le
omit [MeasurableSpace Ω] in
theorem measurable_coord (X : ℕ → Ω → ℝ) (I : Set ℕ) {i : ℕ} (hi : i ∈ I) :
    @Measurable Ω ℝ (observed X I) _ (X i) :=
  measurable_iff_comap_le.mpr (le_iSup_of_le i (le_iSup_of_le hi le_rfl))
omit [MeasurableSpace Ω] in
theorem entry_meas (X : ℕ → Ω → ℝ) (b : ℝ) (j : ℕ) :
    MeasurableSet[observed X (Iio j)] (entry X b j) := by
  have hp (i : ℕ) (hi : i ≤ j) : @Measurable Ω ℝ (observed X (Iio j)) _ (pos X i) :=
    Finset.measurable_sum _ fun a ha =>
      measurable_coord X _ (lt_of_lt_of_le (Finset.mem_range.mp ha) hi)
  have he : entry X b j =
      (pos X j ⁻¹' Icc b (b+1)) ∩ ⋂ i : {i : ℕ // i < j}, (pos X i ⁻¹' Icc b (b+1))ᶜ := by
    ext ω
    simp [entry]
  rw [he]
  exact ((hp j le_rfl) measurableSet_Icc).inter
    (MeasurableSet.iInter fun i => ((hp i i.property.le) measurableSet_Icc).compl)
omit [MeasurableSpace Ω] in
theorem short_meas (X : ℕ → Ω → ℝ) (j k : ℕ) :
    MeasurableSet[observed X (Ici j)] (short X j k) := by
  have hh : @Measurable Ω ℝ (observed X (Ici j)) _ (future X j k) :=
    Finset.measurable_sum _ fun i _ => measurable_coord X _ (Nat.le_add_right _ _)
  exact hh measurableSet_Iic
theorem entry_indep_short (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (b : ℝ) (j k : ℕ) :
    μ (entry X b j ∩ short X j k) = μ (entry X b j) * μ (short X j k) := by
  have h := (iIndepFun_iff_iIndep (fun _ => (inferInstance : MeasurableSpace ℝ)) X μ).mp hi
  exact (indep_iSup_of_disjoint (fun i => (hX i).comap_le) h
    (disjoint_left.mpr (fun _ ha hb => not_lt_of_ge (mem_Ici.mp hb) (mem_Iio.mp ha)) : Disjoint (Iio j) (Ici j))
    |>.indepSet_of_measurableSet (entry_meas X b j) (short_meas X j k)).measure_inter_eq_mul
omit [MeasurableSpace Ω] in
theorem pos_add (X : ℕ → Ω → ℝ) (j k : ℕ) (ω : Ω) :
    pos X (j+k) ω = pos X j ω + future X j k ω := by
  exact Finset.sum_range_add (fun i => X i ω) j k
omit [MeasurableSpace Ω] in
theorem cover (X : ℕ → Ω → ℝ) (b : ℝ) (n : ℕ) :
    {ω | pos X n ω ∈ Icc b (b+1)} ⊆
      ⋃ j : ℕ, ⋃ (_ : j ≤ n), entry X b j ∩ short X j (n-j) := by
  classical
  intro ω hw
  have hx : ∃ j, pos X j ω ∈ Icc b (b+1) := ⟨n,hw⟩
  let j := Nat.find hx
  have hj : j ≤ n := Nat.find_min' hx hw
  have he : ω ∈ entry X b j := ⟨Nat.find_spec hx, fun i hi => Nat.find_min hx hi⟩
  have hs : ω ∈ short X j (n-j) := by
    have h := pos_add X j (n-j) ω
    rw [Nat.add_sub_of_le hj] at h
    have h1 : b ≤ pos X j ω := he.1.1
    have h2 : pos X n ω ≤ b+1 := hw.2
    change future X j (n-j) ω ≤ 1
    linarith
  exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,he,hs⟩⟩
omit [MeasurableSpace Ω] in
theorem entry_disjoint (X : ℕ → Ω → ℝ) (b : ℝ) :
    Pairwise (fun i j => Disjoint (entry X b i) (entry X b j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro ω hωi hωj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hωj.2 i h hωi.1
  · exact hωi.2 j h hωj.1
theorem uniform_of_tail (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (b : ℝ)
    (M : ℝ≥0∞) (hM : ∀ j, (∑' k, μ (short X j k)) ≤ M) :
    (∑' n, μ {ω | pos X n ω ∈ Icc b (b+1)}) ≤ M := by
  classical
  let a (n j : ℕ) := if j ≤ n then μ (entry X b j) * μ (short X j (n-j)) else 0
  have hrow (n : ℕ) : μ {ω | pos X n ω ∈ Icc b (b+1)} ≤ ∑' j, a n j := by
    refine (measure_mono (cover X b n)).trans ((measure_iUnion_le _).trans ?_)
    apply tsum_le_tsum
    intro j
    unfold a
    by_cases hj : j ≤ n
    · simp [hj, entry_indep_short μ X hX hi b j (n-j)]
    · simp [hj]
  have hcol (j : ℕ) : (∑' n, a n j) ≤ μ (entry X b j) * M := by
    let e : ℕ ≃ {n : ℕ // j ≤ n} :=
      { toFun := fun k => ⟨j+k, Nat.le_add_right _ _⟩
        invFun := fun n => n.val-j
        left_inv := fun k => by change j+k-j=k; omega
        right_inv := fun n => Subtype.ext (Nat.add_sub_of_le n.property) }
    calc
      _ = ∑' n : {n : ℕ // j ≤ n}, μ (entry X b j) * μ (short X j (n.val-j)) := by
        change _ = ∑' n : Set.Ici j, (fun n : ℕ => μ (entry X b j) * μ (short X j (n-j))) n
        calc
          _ = ∑' n, (Set.Ici j).indicator (fun n => μ (entry X b j) * μ (short X j (n-j))) n := by
            apply tsum_congr
            intro n
            simp [a, indicator]
          _ = _ := (tsum_subtype (Set.Ici j) (fun n => μ (entry X b j) * μ (short X j (n-j)))).symm
      _ = ∑' k, μ (entry X b j) * μ (short X j k) := by
        rw [← e.tsum_eq]
        apply tsum_congr
        intro k
        simp [e]
      _ = _ * (∑' k, μ (short X j k)) := ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr; exact hM j
  have hp : (∑' j, μ (entry X b j)) ≤ 1 := by
    rw [← measure_iUnion (entry_disjoint X b) (fun j => observed_le X hX _ _ (entry_meas X b j))]
    exact prob_le_one
  calc
    _ ≤ ∑' n, ∑' j, a n j := tsum_le_tsum hrow
    _ = ∑' j, ∑' n, a n j := tsum_comm
    _ ≤ ∑' j, μ (entry X b j) * M := tsum_le_tsum hcol
    _ = (∑' j, μ (entry X b j)) * M := ENNReal.tsum_mul_right
    _ ≤ 1*M := by gcongr
    _ = M := one_mul M
theorem uniform_geometric (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (b θ m : ℝ) (ht : 0 < θ) (hm : 0 ≤ m) (hm1 : m < 1)
    (hint : ∀ j k, Integrable (fun ω => Real.exp (-θ * future X j k ω)) μ)
    (hex : ∀ j k, (∫ ω, Real.exp (-θ * future X j k ω) ∂μ) = m^k) :
    (∑' n, μ {ω | pos X n ω ∈ Icc b (b+1)}) ≤ ENNReal.ofReal (Real.exp θ / (1-m)) := by
  let K := Real.exp θ
  apply uniform_of_tail μ X hX hi b
  intro j
  have hbound (k : ℕ) : μ (short X j k) ≤ ENNReal.ofReal (K * m^k) := by
    have hset : {ω | future X j k ω ≤ (1:ℝ)} =
        {ω | Real.exp (-θ * (1:ℝ)) ≤ Real.exp (-θ * future X j k ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
      constructor
      · intro h
        exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ht.le)
      · intro h
        by_contra! hbad
        have hh := mul_lt_mul_of_pos_left hbad ht
        linarith only [h,hh]
    have hmkv := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ (fun ω => (Real.exp_pos (-θ*future X j k ω)).le)) (hint j k)
      (Real.exp (-θ*(1:ℝ)))
    rw [← hset, hex j k] at hmkv
    have hh : μ.real {ω | future X j k ω ≤ (1:ℝ)} ≤ K * m^k := by
      have hh' : μ.real {ω | future X j k ω ≤ (1:ℝ)} ≤ m^k / Real.exp (-θ*(1:ℝ)) :=
        (le_div_iff₀ (Real.exp_pos (-θ*(1:ℝ)))).2 (by rwa [mul_comm])
      rw [neg_mul, Real.exp_neg, div_inv_eq_mul, mul_comm] at hh'
      simpa only [mul_one] using hh'
    change μ {ω | future X j k ω ≤ 1} ≤ _
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hh

  calc
    _ ≤ ∑' k, ENNReal.ofReal (K * m^k) := tsum_le_tsum hbound
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k => mul_nonneg (Real.exp_pos _).le (pow_nonneg hm k))
        ((summable_geometric_of_lt_one hm hm1).mul_left K)]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hm hm1]
      rfl
theorem uniform_iid (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (b θ m : ℝ) (ht : 0 < θ) (hm : 0 ≤ m) (hm1 : m < 1)
    (hint : ∀ i, Integrable (fun ω => Real.exp (-θ * X i ω)) μ)
    (hex : ∀ i, (∫ ω, Real.exp (-θ * X i ω) ∂μ) = m) :
    (∑' n, μ {ω | pos X n ω ∈ Icc b (b+1)}) ≤ ENNReal.ofReal (Real.exp θ / (1-m)) := by
  let F (i : ℕ) (ω : Ω) := Real.exp (-θ * X i ω)
  have hFm (i : ℕ) : Measurable (F i) :=
    Real.measurable_exp.comp (measurable_const.mul (hX i))
  have hind : iIndepFun (fun i ω => ENNReal.ofReal (F i ω)) μ := by
    apply hi.comp (fun _ x => ENNReal.ofReal (Real.exp (-θ*x)))
    intro i
    exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal
  have hl (j k : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * future X j k ω)) ∂μ = ENNReal.ofReal (m^k) := by
    let G (i : ℕ) := j+i
    have hG : Function.Injective G := fun _ _ h => Nat.add_left_cancel h
    simp only [future, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    change (∫⁻ ω, ∏ i ∈ Finset.range k, ENNReal.ofReal (F (G i) ω) ∂μ) = _
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ (hind.precomp hG)
      (fun i => (hFm (G i)).ennreal_ofReal)]
    calc
      _ = ∏ _ ∈ Finset.range k, ENNReal.ofReal m := by
        apply Finset.prod_congr rfl
        intro i _
        change (∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * X (G i) ω)) ∂μ) = _
        rw [← ofReal_integral_eq_lintegral_ofReal (hint (G i))
          (ae_of_all μ (fun _ => (Real.exp_pos _).le)), hex]
      _ = _ := by simp [ENNReal.ofReal_pow hm]
  have hI (j k : ℕ) : Integrable (fun ω => Real.exp (-θ * future X j k ω)) μ := by
    have hmeas : Measurable (future X j k) := Finset.measurable_sum _ (fun i _ => hX (j+i))
    refine ⟨(Real.measurable_exp.comp (measurable_const.mul hmeas)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ (fun _ => (Real.exp_pos _).le)), hl]
    exact ENNReal.ofReal_lt_top
  apply uniform_geometric μ X hX hi b θ m ht hm hm1 hI
  intro j k
  have e := ofReal_integral_eq_lintegral_ofReal (hI j k) (ae_of_all μ (fun _ => (Real.exp_pos _).le))
  rw [hl] at e
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun _ => (Real.exp_pos _).le))
    (pow_nonneg hm k)).mp e
end ExcursionOccupation
