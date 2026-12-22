module

public import ExcursionPerpetuityAtRoot
public import ExcursionPerpetuityMomentsAtRoot
public import Mathlib.Probability.Independence.Integration

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
namespace ExcursionAffine
open ExcursionPerpetuityAtRoot

theorem measurable_perpetuity : Measurable (perpetuity (fun i (a : ℕ → ℝ) => a i)) := by
  unfold perpetuity
  exact Measurable.tsum (fun n => Finset.measurable_prod _ (fun i _ => measurable_pi_apply i))

theorem head_indep_perpetuity_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : ℕ → Ω → ℝ) (hA : ∀ n, Measurable (A n)) (hi : iIndepFun A μ) :
    IndepFun (A 0) (perpetuity (fun i => A (i+1))) μ := by
  let S : Set ℕ := {0}
  let T : Set ℕ := {i | 0 < i}
  have disj : Disjoint S T := by simp [S,T,Set.disjoint_singleton_left]
  have h := iIndepFun.indepFun_set S T disj hi hA
  let P : (ℕ → ℝ) → ℝ := perpetuity (fun i a => a i)
  have hP : Measurable P := measurable_perpetuity
  let z : S := ⟨0, by simp [S]⟩
  let f : (S → ℝ) → ℝ := fun a => a z
  let g : (T → ℝ) → ℝ := fun a => P (fun i => a ⟨i+1, Nat.zero_lt_succ i⟩)
  have hf : Measurable f := measurable_pi_apply z
  have hg : Measurable g := hP.comp (Measurable.of_eval (fun i => measurable_pi_apply (⟨i+1,Nat.zero_lt_succ i⟩ : T)))
  exact h.comp hf hg

theorem ae_affine_identity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {k : ℝ} (hk : 0 < k) (hkI : Integrable (fun x => (A 0 x)^k) μ)
    (hroot : (∫ x, (A 0 x)^k ∂μ) = 1) :
    perpetuity A =ᵐ[μ] fun x => 1 + A 0 x * perpetuity (fun i => A (i+1)) x := by
  let B : ℕ → Ω → ℝ := fun i => A (i+1)
  have hb0 : Measure.map (B 0) μ = Measure.map (A 0) μ := hd 1
  have hbI : Integrable (fun x => (B 0 x)^k) μ := by
    let f : ℝ → ℝ := fun y => y^k
    have hfm : Measurable f := (Real.continuous_rpow_const hk.le).measurable
    have h := (integrable_map_measure hfm.aestronglyMeasurable (hA 0).aemeasurable).2 hkI
    rw [← hb0] at h
    exact (integrable_map_measure hfm.aestronglyMeasurable (hA 1).aemeasurable).1 h
  have hbroot : (∫ x, (B 0 x)^k ∂μ) = 1 := by
    let f : ℝ → ℝ := fun y => y^k
    have hfm : Measurable f := (Real.continuous_rpow_const hk.le).measurable
    change (∫ x, f (A 1 x) ∂μ) = 1
    rw [← integral_map (hA 1).aemeasurable hfm.aestronglyMeasurable, hd,
      integral_map (hA 0).aemeasurable hfm.aestronglyMeasurable]
    exact hroot
  have hbnot : ¬ (B 0 =ᵐ[μ] fun _ => (1 : ℝ)) := by
    intro hz
    apply hnot
    have hM : Measure.map (A 0) μ = Measure.dirac 1 := by
      rw [← hb0, Measure.map_congr hz, Measure.map_const, measure_univ, one_smul]
    have hA0 := Measure.map_apply (μ := μ) (hA 0) (measurableSet_singleton (1:ℝ))
    rw [hM, Measure.dirac_apply_of_mem (by simp)] at hA0
    exact (mem_ae_iff_prob_eq_one (μ := μ) (hA 0 (measurableSet_singleton (1:ℝ)))).2 hA0.symm
  have bconv := prefix_ae_tendsto B (fun i => hA (i+1)) (fun i => hn (i+1))
    (hi.precomp (fun a b h => by omega)) (fun i => (hd (i+1)).trans hb0.symm)
    hbnot hk hbI hbroot
  filter_upwards [prefix_ae_tendsto A hA hn hi hd hnot hk hkI hroot, bconv] with x hx hbx
  have he (n : ℕ) : partialSum A (n+1) x = 1 + A 0 x * partialSum B n x := by
    unfold partialSum
    rw [Finset.sum_range_succ']
    simp only [Finset.prod_range_succ', Finset.prod_range_zero, ← Finset.mul_sum, B, add_comm, mul_comm]
  apply tendsto_nhds_unique (hx.comp (tendsto_add_atTop_nat 1))
  simpa only [Function.comp_def, he] using tendsto_const_nhds.add (tendsto_const_nhds.mul hbx)

theorem measurable_partialSum (A : ℕ → Ω → ℝ) [MeasurableSpace Ω]
    (hA : ∀ n, Measurable (A n)) (n : ℕ) : Measurable (partialSum A n) :=
  Finset.measurable_sum _ (fun _ _ => Finset.measurable_prod _ (fun i _ => hA i))

theorem partialSum_map_eq_of_same_marginals {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A B : ℕ → Ω → ℝ) (hA : ∀ n, Measurable (A n)) (hB : ∀ n, Measurable (B n))
    (hiA : iIndepFun A μ) (hiB : iIndepFun B μ)
    (hmap : ∀ n, Measure.map (A n) μ = Measure.map (B n) μ) (n : ℕ) :
    Measure.map (partialSum A n) μ = Measure.map (partialSum B n) μ := by
  let extend (v : Fin n → ℝ) (i : ℕ) : ℝ := if hi : i<n then v ⟨i,hi⟩ else 0
  let P (v : Fin n → ℝ) := partialSum (fun i v => extend v i) n v
  have hP : Measurable P := by
    apply measurable_partialSum
    intro i
    by_cases h : i < n
    · simpa [extend,h] using (measurable_pi_apply (⟨i,h⟩ : Fin n) : Measurable (fun a : Fin n → ℝ => a ⟨i,h⟩))
    · simp [extend,h]
  have hcom (C : ℕ → Ω → ℝ) : P ∘ (fun x (i : Fin n) => C i x) = partialSum C n := by
    funext x
    simp only [P,partialSum,Function.comp_apply]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.prod_congr rfl
    intro i hi
    have h : i<n := (Finset.mem_range.mp hi).trans (Finset.mem_range.mp hj)
    simp [extend,h]
  have iA' : iIndepFun (fun i : Fin n => A i.val) μ := hiA.precomp Fin.val_injective
  have iB' : iIndepFun (fun i : Fin n => B i.val) μ := hiB.precomp Fin.val_injective
  rw [← hcom A, ← hcom B, ← Measure.map_map hP (Measurable.of_eval (fun i : Fin n => hA i)),
    ← Measure.map_map hP (Measurable.of_eval (fun i : Fin n => hB i))]
  rw [iIndepFun.map_fun_eq_pi_map (fun i : Fin n => (hA i).aemeasurable) iA',
    iIndepFun.map_fun_eq_pi_map (fun i : Fin n => (hB i).aemeasurable) iB']
  simp only [hmap]

theorem map_le_limit_cdf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (S : ℕ → Ω → ℝ) (L : Ω → ℝ)
    (hS : ∀ n, Measurable (S n)) (hL : Measurable L)
    (hm : ∀ x, Monotone (fun n => S n x))
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => S n x) atTop (𝓝 (L x))) (t : ℝ) :
    Tendsto (fun n => Measure.map (S n) μ (Set.Iic t)) atTop
      (𝓝 (Measure.map L μ (Set.Iic t))) := by
  let E (n : ℕ) := S n ⁻¹' Set.Iic t
  have eq : (⋂ n, E n) =ᵐ[μ] L ⁻¹' Set.Iic t := by
    filter_upwards [hl] with x hx
    change (x ∈ ⋂ n, E n) ↔ (L x ≤ t)
    simp only [Set.mem_iInter]
    constructor
    · intro h
      exact le_of_tendsto' hx h
    · intro h n
      exact (ge_of_tendsto hx ((eventually_ge_atTop n).mono (fun j hj => hm x hj))).trans h
  have ht := tendsto_measure_iInter_atTop (μ := μ) (s := E)
    (fun n => ((hS n) measurableSet_Iic).nullMeasurableSet)
    (fun _ _ h x hx => (hm x h).trans hx) ⟨0, measure_ne_top μ _⟩
  rw [measure_congr eq] at ht
  simpa only [Function.comp_def, E, Measure.map_apply (hS _) measurableSet_Iic,
    Measure.map_apply hL measurableSet_Iic] using ht

theorem map_limits_eq_of_same_prefix_laws {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (S T : ℕ → Ω → ℝ) (L M : Ω → ℝ)
    (hS : ∀ n, Measurable (S n)) (hT : ∀ n, Measurable (T n))
    (hL : Measurable L) (hM : Measurable M)
    (hs : ∀ x, Monotone (fun n => S n x)) (ht : ∀ x, Monotone (fun n => T n x))
    (hsl : ∀ᵐ x ∂μ, Tendsto (fun n => S n x) atTop (𝓝 (L x)))
    (htl : ∀ᵐ x ∂μ, Tendsto (fun n => T n x) atTop (𝓝 (M x)))
    (he : ∀ n, Measure.map (S n) μ = Measure.map (T n) μ) :
    Measure.map L μ = Measure.map M μ := by
  apply Measure.ext_of_Iic
  intro t
  apply tendsto_nhds_unique (map_le_limit_cdf S L hS hL hs hsl t)
  simpa only [he] using map_le_limit_cdf T M hT hM ht htl t

theorem shift_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {k : ℝ} (hk : 0 < k) (hkI : Integrable (fun x => (A 0 x)^k) μ)
    (hroot : (∫ x, (A 0 x)^k ∂μ) = 1) :
    Measure.map (perpetuity A) μ = Measure.map (perpetuity (fun i => A (i+1))) μ := by
  let B : ℕ → Ω → ℝ := fun i => A (i+1)
  have hb0 : Measure.map (B 0) μ = Measure.map (A 0) μ := hd 1
  have hbI : Integrable (fun x => (B 0 x)^k) μ := by
    let f : ℝ → ℝ := fun y => y^k
    have hfm : Measurable f := (Real.continuous_rpow_const hk.le).measurable
    have h := (integrable_map_measure hfm.aestronglyMeasurable (hA 0).aemeasurable).2 hkI
    rw [← hb0] at h
    exact (integrable_map_measure hfm.aestronglyMeasurable (hA 1).aemeasurable).1 h
  have hbroot : (∫ x, (B 0 x)^k ∂μ) = 1 := by
    let f : ℝ → ℝ := fun y => y^k
    have hfm : Measurable f := (Real.continuous_rpow_const hk.le).measurable
    change (∫ x, f (A 1 x) ∂μ) = 1
    rw [← integral_map (hA 1).aemeasurable hfm.aestronglyMeasurable, hd,
      integral_map (hA 0).aemeasurable hfm.aestronglyMeasurable]
    exact hroot
  have hbnot : ¬ (B 0 =ᵐ[μ] fun _ => (1 : ℝ)) := by
    intro hz
    apply hnot
    have hM : Measure.map (A 0) μ = Measure.dirac 1 := by
      rw [← hb0, Measure.map_congr hz, Measure.map_const, measure_univ, one_smul]
    have hA0 := Measure.map_apply (μ := μ) (hA 0) (measurableSet_singleton (1:ℝ))
    rw [hM, Measure.dirac_apply_of_mem (by simp)] at hA0
    exact (mem_ae_iff_prob_eq_one (μ := μ) (hA 0 (measurableSet_singleton (1:ℝ)))).2 hA0.symm
  have bconv := prefix_ae_tendsto B (fun i => hA (i+1)) (fun i => hn (i+1))
    (hi.precomp (fun a b h => by omega)) (fun i => (hd (i+1)).trans hb0.symm)
    hbnot hk hbI hbroot
  have hm (C : ℕ → Ω → ℝ) (hC : ∀ i, Measurable (C i)) : Measurable (perpetuity C) := by
    exact measurable_perpetuity.comp (Measurable.of_eval hC)
  have hmono (C : ℕ → Ω → ℝ) (hC : ∀ i x, 0 ≤ C i x) (x : Ω) :
      Monotone (fun n => partialSum C n x) := by
    intro n m hnm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hnm)
      (fun j _ _ => Finset.prod_nonneg (fun i _ => hC i x))
  refine map_limits_eq_of_same_prefix_laws (partialSum A) (partialSum B)
    (perpetuity A) (perpetuity B) (measurable_partialSum A hA)
    (measurable_partialSum B (fun i => hA (i+1))) (hm A hA) (hm B (fun i => hA (i+1)))
    (hmono A hn) (hmono B (fun i => hn (i+1))) ?_ bconv ?_
  · exact prefix_ae_tendsto A hA hn hi hd hnot hk hkI hroot
  · exact partialSum_map_eq_of_same_marginals A B hA (fun i => hA (i+1)) hi
      (hi.precomp (fun a b h => by omega)) (fun i => (hd i).trans (hd (i+1)).symm)

theorem affine_distribution {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {k : ℝ} (hk : 0 < k) (hkI : Integrable (fun x => (A 0 x)^k) μ)
    (hroot : (∫ x, (A 0 x)^k ∂μ) = 1) :
    Measure.map (perpetuity A) μ =
      Measure.map (fun z : ℝ × ℝ => 1 + z.1 * z.2)
        ((Measure.map (A 0) μ).prod (Measure.map (perpetuity A) μ)) := by
  let B : Ω → ℝ := perpetuity (fun i => A (i+1))
  have hB : Measurable B :=
    measurable_perpetuity.comp (Measurable.of_eval (fun i => hA (i+1)))
  let F : ℝ × ℝ → ℝ := fun z => 1 + z.1 * z.2
  have hF : Measurable F := measurable_const.add (measurable_fst.mul measurable_snd)
  have hAB : Measurable (fun x => (A 0 x, B x)) := (hA 0).prodMk hB
  have hp := (head_indep_perpetuity_tail A hA hi).map_prod_eq_prod_map_map
    (hA 0).aemeasurable hB.aemeasurable
  calc
    _ = Measure.map (F ∘ (fun x => (A 0 x,B x))) μ :=
      Measure.map_congr (ae_affine_identity A hA hn hi hd hnot hk hkI hroot)
    _ = Measure.map F ((Measure.map (A 0) μ).prod (Measure.map B μ)) := by
      rw [← Measure.map_map hF hAB, hp]
    _ = _ := by rw [shift_law A hA hn hi hd hnot hk hkI hroot]

theorem stationary_lower_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {k p : ℝ} (hp : 0 < p) (hpk : p < k)
    (hkI : Integrable (fun x => (A 0 x)^k) μ)
    (hroot : (∫ x, (A 0 x)^k ∂μ) = 1) :
    Integrable (fun x => (perpetuity A x - 1)^p) μ ∧
    (∫ x, (perpetuity A x - 1)^p ∂μ) =
      (∫ x, (A 0 x)^p ∂μ) * (∫ x, (perpetuity A x)^p ∂μ) := by
  have hk := hp.trans hpk
  let B : Ω → ℝ := perpetuity (fun i => A (i+1))
  have hb : Measurable B :=
    measurable_perpetuity.comp (Measurable.of_eval (fun i => hA (i+1)))
  have ha : Measurable (perpetuity A) := measurable_perpetuity.comp (Measurable.of_eval hA)
  have hBnonneg (x : Ω) : 0 ≤ B x :=
    tsum_nonneg (fun _ => Finset.prod_nonneg (fun j _ => hn (j+1) x))
  let g : ℝ → ℝ := fun x => x^p
  have hg : Measurable g := (Real.continuous_rpow_const hp.le).measurable
  have hdistr := shift_law A hA hn hi hd hnot hk hkI hroot
  have Hmom := perpetuity_integrable_rpow A hA hn hi hd hnot hp hpk hkI hroot
  have H'mom : Integrable (g ∘ B) μ := by
    have a := (integrable_map_measure hg.aestronglyMeasurable ha.aemeasurable).2 Hmom
    rw [hdistr] at a
    exact (integrable_map_measure hg.aestronglyMeasurable hb.aemeasurable).1 a
  have hmom_eq : (∫ x, g (B x) ∂μ) = ∫ x, g (perpetuity A x) ∂μ := by
    rw [← integral_map hb.aemeasurable hg.aestronglyMeasurable, ← hdistr,
      integral_map ha.aemeasurable hg.aestronglyMeasurable]
  have hind := (head_indep_perpetuity_tail A hA hi).comp hg hg
  obtain ⟨hAI, _⟩ := ExcursionStrictMoment.subroot (A 0) (hA 0) (hn 0) hnot hp hpk hkI hroot
  have hAE : (fun x => (perpetuity A x - 1)^p) =ᵐ[μ] ((g ∘ A 0) * (g ∘ B)) := by
    filter_upwards [ae_affine_identity A hA hn hi hd hnot hk hkI hroot] with x hx
    change (perpetuity A x - 1)^p = (A 0 x)^p * (B x)^p
    rw [show perpetuity A x - 1 = A 0 x * B x by change perpetuity A x = 1 + A 0 x * B x at hx; linarith]
    exact Real.mul_rpow (hn 0 x) (hBnonneg x)
  constructor
  · exact (hind.integrable_mul hAI H'mom).congr hAE.symm
  · rw [integral_congr_ae hAE, hind.integral_mul_eq_mul_integral hAI.aestronglyMeasurable
      H'mom.aestronglyMeasurable]
    change (∫ x, (A 0 x)^p ∂μ) * (∫ x, g (B x) ∂μ) = _
    rw [hmom_eq]

end ExcursionAffine
