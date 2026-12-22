module

public import ExcursionNonlinearStationary

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace ExcursionJointStationarity
open ExcursionNonlinearStationary ExcursionStationaryApproximation ExcursionPerpetuityAtRoot

theorem measure_ext_Iic_rect (μ ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b : ℝ, μ (Iic a ×ˢ Iic b) = ν (Iic a ×ˢ Iic b)) : μ = ν := by
  have hfirst (a : ℝ) :
      (μ.restrict (Iic a ×ˢ (univ : Set ℝ))).map Prod.snd =
        (ν.restrict (Iic a ×ˢ (univ : Set ℝ))).map Prod.snd := by
    apply Measure.ext_of_Iic
    intro b
    simp only [Measure.map_apply measurable_snd measurableSet_Iic,
      Measure.restrict_apply (measurable_snd measurableSet_Iic)]
    rw [show Prod.snd ⁻¹' Iic b ∩ (Iic a ×ˢ (univ : Set ℝ)) = Iic a ×ˢ Iic b by ext z; simp [and_comm, Prod.le_def]]
    exact h a b
  have hrect (a : ℝ) (B : Set ℝ) (hB : MeasurableSet B) : μ (Iic a ×ˢ B) = ν (Iic a ×ˢ B) := by
    have he := congrArg (fun m : Measure ℝ => m B) (hfirst a)
    simp only [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)] at he
    rw [show Prod.snd ⁻¹' B ∩ (Iic a ×ˢ (univ : Set ℝ)) = Iic a ×ˢ B by ext z; simp [and_comm]] at he
    exact he
  apply Measure.ext_prod
  intro A B hA hB
  have hsecond : (μ.restrict ((univ : Set ℝ) ×ˢ B)).map Prod.fst =
      (ν.restrict ((univ : Set ℝ) ×ˢ B)).map Prod.fst := by
    apply Measure.ext_of_Iic
    intro a
    simp only [Measure.map_apply measurable_fst measurableSet_Iic,
      Measure.restrict_apply (measurable_fst measurableSet_Iic)]
    rw [show Prod.fst ⁻¹' Iic a ∩ ((univ : Set ℝ) ×ˢ B) = Iic a ×ˢ B by ext z; simp]
    exact hrect a B hB
  have he := congrArg (fun m : Measure ℝ => m A) hsecond
  simp only [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)] at he
  rw [show Prod.fst ⁻¹' A ∩ ((univ : Set ℝ) ×ˢ B) = A ×ˢ B by ext z; simp] at he
  exact he

theorem pair_limits_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F G H J : ℕ → Ω → ℝ) (f g h j : Ω → ℝ)
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    (hH : ∀ n, Measurable (H n)) (hJ : ∀ n, Measurable (J n))
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) (hj : Measurable j)
    (mF : ∀ x, Monotone (fun n => F n x)) (mG : ∀ x, Monotone (fun n => G n x))
    (mH : ∀ x, Monotone (fun n => H n x)) (mJ : ∀ x, Monotone (fun n => J n x))
    (lF : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (lG : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (g x)))
    (lH : ∀ᵐ x ∂μ, Tendsto (fun n => H n x) atTop (𝓝 (h x)))
    (lJ : ∀ᵐ x ∂μ, Tendsto (fun n => J n x) atTop (𝓝 (j x)))
    (he : ∀ n, Measure.map (fun x => (F n x,G n x)) μ = Measure.map (fun x => (H n x,J n x)) μ) :
    Measure.map (fun x => (f x,g x)) μ = Measure.map (fun x => (h x,j x)) μ := by
  apply measure_ext_Iic_rect
  intro a b
  let q : ℝ × ℝ → ℝ := fun z => max (z.1-a) (z.2-b)
  have hq : Measurable q := (measurable_fst.sub measurable_const).max (measurable_snd.sub measurable_const)
  have hset : q ⁻¹' Iic 0 = Iic a ×ˢ Iic b := by
    ext z
    simp [q, max_le_iff, Prod.le_def]
  have hcompare := ExcursionAffine.map_limits_eq_of_same_prefix_laws
    (fun n x => max (F n x-a) (G n x-b)) (fun n x => max (H n x-a) (J n x-b))
    (fun x => max (f x-a) (g x-b)) (fun x => max (h x-a) (j x-b))
    (fun n => ((hF n).sub measurable_const).max ((hG n).sub measurable_const))
    (fun n => ((hH n).sub measurable_const).max ((hJ n).sub measurable_const))
    ((hf.sub measurable_const).max (hg.sub measurable_const))
    ((hh.sub measurable_const).max (hj.sub measurable_const))
    (fun x _ _ hnm => max_le_max (sub_le_sub_right (mF x hnm) _) (sub_le_sub_right (mG x hnm) _))
    (fun x _ _ hnm => max_le_max (sub_le_sub_right (mH x hnm) _) (sub_le_sub_right (mJ x hnm) _))
    (by filter_upwards [lF,lG] with x u v; exact (u.sub tendsto_const_nhds).max (v.sub tendsto_const_nhds))
    (by filter_upwards [lH,lJ] with x u v; exact (u.sub tendsto_const_nhds).max (v.sub tendsto_const_nhds))
    (by
      intro n
      change Measure.map (q ∘ fun x => (F n x,G n x)) μ = Measure.map (q ∘ fun x => (H n x,J n x)) μ
      rw [← Measure.map_map hq ((hF n).prodMk (hG n)), ← Measure.map_map hq ((hH n).prodMk (hJ n)), he])
  change Measure.map (q ∘ fun x => (f x,g x)) μ = Measure.map (q ∘ fun x => (h x,j x)) μ at hcompare
  rw [← Measure.map_map hq (hf.prodMk hg), ← Measure.map_map hq (hh.prodMk hj)] at hcompare
  have H := congrArg (fun m : Measure ℝ => m (Iic 0)) hcompare
  simpa only [Measure.map_apply hq measurableSet_Iic,hset] using H


theorem sequence_prefix_map_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i))
    (hB : ∀ i, Measurable (B i)) (iA : iIndepFun A μ) (iB : iIndepFun B μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (B i) μ) (n : ℕ)
    (t : ℝ) :
    Measure.map (fun x => (pull t n (fun i => A i x), partialSum A n x)) μ =
      Measure.map (fun x => (pull t n (fun i => B i x), partialSum B n x)) μ := by
  let extend (v : Fin n → ℝ) (i : ℕ) : ℝ := if h : i<n then v ⟨i,h⟩ else 0
  let P (v : Fin n → ℝ) := (pull t n (extend v), partialSum (fun i v => extend v i) n v)
  have hext (i : ℕ) : Measurable (fun v : Fin n → ℝ => extend v i) := by
    by_cases h : i<n
    · simpa [extend,h] using
        (measurable_pi_apply (⟨i,h⟩ : Fin n) : Measurable (fun v : Fin n → ℝ => v ⟨i,h⟩))
    · have he : (fun v : Fin n → ℝ => extend v i) = fun _ => 0 := by
        funext v
        simp [extend,h]
      rw [he]
      exact measurable_const
  have hP : Measurable P := (pull_measurable t _ hext n).prodMk
    (ExcursionAffine.measurable_partialSum _ hext n)
  have hcom (C : ℕ → Ω → ℝ) : P ∘ (fun x (i : Fin n) => C i x) =
      fun x => (pull t n (fun i => C i x), partialSum C n x) := by
    funext x
    apply Prod.ext
    · exact pull_congr t n _ _ (fun i hi => by simp [extend,hi])
    · simp only [P, partialSum, Function.comp_apply]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.prod_congr rfl
      intro i hi
      have h : i<n := (Finset.mem_range.mp hi).trans (Finset.mem_range.mp hj)
      simp [extend,h]
  rw [← hcom A, ← hcom B, ← Measure.map_map hP (Measurable.of_eval (fun i : Fin n => hA i)),
    ← Measure.map_map hP (Measurable.of_eval (fun i : Fin n => hB i))]
  rw [iIndepFun.map_fun_eq_pi_map (fun i : Fin n => (hA i).aemeasurable) (iA.precomp Fin.val_injective),
    iIndepFun.map_fun_eq_pi_map (fun i : Fin n => (hB i).aemeasurable) (iB.precomp Fin.val_injective)]
  simp only [hd]

theorem stationary_joint_shift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (h₁ : ∀ᵐ x ∂μ, Tendsto (fun n => partialSum A n x) atTop (𝓝 (perpetuity A x)))
    (h₂ : ∀ᵐ x ∂μ, Tendsto (fun n => partialSum (fun i => A (i+1)) n x) atTop
      (𝓝 (perpetuity (fun i => A (i+1)) x))) :
    Measure.map (fun x => (limit t (fun i => A i x),perpetuity A x)) μ =
      Measure.map (fun x => (limit t (fun i => A (i+1) x),perpetuity (fun i => A (i+1)) x)) μ := by
  let B : ℕ → Ω → ℝ := fun i => A (i+1)
  have hB : ∀ i, Measurable (B i) := fun i => hA (i+1)
  have hb : ∀ i x, 0 ≤ B i x := fun i x => ha (i+1) x
  have hmono (C : ℕ → Ω → ℝ) (hC : ∀ i x, 0 ≤ C i x) (x : Ω) :
      Monotone (fun n => partialSum C n x) := by
    intro n m hnm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hnm)
      (fun j _ _ => Finset.prod_nonneg (fun i _ => hC i x))
  have hm (C : ℕ → Ω → ℝ) (hC : ∀ i, Measurable (C i)) : Measurable (perpetuity C) :=
    ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval hC)
  exact pair_limits_eq μ
    (fun n x => pull t n (fun i => A i x)) (partialSum A)
    (fun n x => pull t n (fun i => B i x)) (partialSum B)
    _ _ _ _ (pull_measurable t A hA) (ExcursionAffine.measurable_partialSum A hA)
    (pull_measurable t B hB) (ExcursionAffine.measurable_partialSum B hB)
    (limit_measurable ht A hA ha) (hm A hA)
    (limit_measurable ht B hB hb) (hm B hB)
    (fun x => pull_mono ht _ (fun i => ha i x)) (hmono A ha)
    (fun x => pull_mono ht _ (fun i => hb i x)) (hmono B hb)
    (.of_forall (fun x => pull_tendsto ht _ (fun i => ha i x))) h₁
    (.of_forall (fun x => pull_tendsto ht _ (fun i => hb i x))) h₂
    (sequence_prefix_map_eq μ A B hA hB hi (hi.precomp (fun a b h => by omega))
      (fun i => (hd i).trans (hd (i+1)).symm) · t)

theorem head_independent_joint_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x) (hi : iIndepFun A μ) :
    IndepFun (A 0) (fun x => (limit t (fun i => A (i+1) x),perpetuity (fun i => A (i+1)) x)) μ := by
  let S : Set ℕ := {0}
  let T : Set ℕ := {i | 0 < i}
  have disj : Disjoint S T := by simp [S,T,Set.disjoint_singleton_left]
  have h := iIndepFun.indepFun_set S T disj hi hA
  let z : S := ⟨0, by simp [S]⟩
  let f : (S → ℝ) → ℝ := fun a => a z
  let g (a : T → ℝ) : ℝ × ℝ :=
    (limit t (fun i => max 0 (a ⟨i+1, Nat.zero_lt_succ i⟩)),
      perpetuity (fun i (a : T → ℝ) => a ⟨i+1, Nat.zero_lt_succ i⟩) a)
  have hf : Measurable f := measurable_pi_apply z
  have hg₁ : Measurable (fun a : T → ℝ => limit t (fun i => max 0 (a ⟨i+1, Nat.zero_lt_succ i⟩))) :=
    limit_measurable ht _ (fun i => measurable_const.max
      (measurable_pi_apply (⟨i+1,Nat.zero_lt_succ i⟩ : T))) (fun _ _ => le_max_left _ _)
  have hg₂ : Measurable (fun a : T → ℝ =>
      perpetuity (fun i (a : T → ℝ) => a ⟨i+1,Nat.zero_lt_succ i⟩) a) :=
    ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval
    (fun i => measurable_pi_apply (⟨i+1,Nat.zero_lt_succ i⟩ : T)))
  have hg : Measurable g := hg₁.prodMk hg₂
  have he : (fun x => g (fun i : T => A i.val x)) =
      fun x => (limit t (fun i => A (i+1) x),perpetuity (fun i => A (i+1)) x) := by
    funext x
    dsimp [g,perpetuity]
    simp only [max_eq_right (ha _ _)]
  rw [← he]
  exact h.comp hf hg


theorem actual_joint_stationary {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i))
    (ha : ∀ i x, 0 ≤ A i x) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {κ : ℝ} (hk : 0 < κ) (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1) :
    let Y : Ω → ℝ := fun x => limit t (fun i => A (i+1) x)
    let U : Ω → ℝ := fun x => t * (perpetuity (fun i => A (i+1)) x - 1)
    IndepFun (A 0) (fun x => (Y x,U x)) μ ∧
    Measure.map (fun x => (step t (A 0 x) (Y x), affine t (A 0 x) (U x))) μ =
      Measure.map (fun x => (Y x,U x)) μ := by
  dsimp only
  let B : ℕ → Ω → ℝ := fun i => A (i+1)
  have hB : ∀ i, Measurable (B i) := fun i => hA (i+1)
  have hb : ∀ i x, 0 ≤ B i x := fun i x => ha (i+1) x
  have hkiB : Integrable (fun x => (B 0 x)^κ) μ := by
    let f : ℝ → ℝ := fun y => y^κ
    have hf : Measurable f := (Real.continuous_rpow_const hk.le).measurable
    have h := (integrable_map_measure hf.aestronglyMeasurable (hA 0).aemeasurable).2 hki
    rw [← hd 1] at h
    exact (integrable_map_measure hf.aestronglyMeasurable (hA 1).aemeasurable).1 h
  have hrB : (∫ x, (B 0 x)^κ ∂μ) = 1 := by
    let f : ℝ → ℝ := fun y => y^κ
    have hf : Measurable f := (Real.continuous_rpow_const hk.le).measurable
    change (∫ x, f (A 1 x) ∂μ) = 1
    rw [← integral_map (hA 1).aemeasurable hf.aestronglyMeasurable, hd,
      integral_map (hA 0).aemeasurable hf.aestronglyMeasurable]
    exact hroot
  have hnB : ¬ (B 0 =ᵐ[μ] fun _ => (1 : ℝ)) := by
    intro hz
    apply hnot
    have hM : Measure.map (A 0) μ = Measure.dirac 1 := by
      rw [← hd 1, Measure.map_congr hz, Measure.map_const, measure_univ, one_smul]
    have hA0 := Measure.map_apply (μ := μ) (hA 0) (measurableSet_singleton (1:ℝ))
    rw [hM, Measure.dirac_apply_of_mem (by simp)] at hA0
    exact (mem_ae_iff_prob_eq_one (μ := μ) (hA 0 (measurableSet_singleton (1:ℝ)))).2 hA0.symm
  have h₁ := prefix_ae_tendsto A hA ha hi hd hnot hk hki hroot
  have h₂ := prefix_ae_tendsto B hB hb (hi.precomp (fun a b h => by omega))
    (fun i => (hd (i+1)).trans (hd 1).symm) hnB hk hkiB hrB
  let P : ℝ × ℝ → ℝ × ℝ := fun z => (z.1,t*(z.2-1))
  have hP : Measurable P := measurable_fst.prodMk (measurable_const.mul (measurable_snd.sub measurable_const))
  constructor
  · exact (head_independent_joint_tail μ ht A hA ha hi).comp measurable_id hP
  · let YA (x : Ω) := limit t (fun i => A i x)
    let YB (x : Ω) := limit t (fun i => B i x)
    have hYa : Measurable YA := limit_measurable ht A hA ha
    have hYb : Measurable YB := limit_measurable ht B hB hb
    have hHa : Measurable (perpetuity A) :=
      ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval hA)
    have hHb : Measurable (perpetuity B) :=
      ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval hB)
    have he : Measure.map (P ∘ (fun x => (YA x,perpetuity A x))) μ =
        Measure.map (P ∘ (fun x => (YB x,perpetuity B x))) μ := by
      rw [← Measure.map_map hP (hYa.prodMk hHa), ← Measure.map_map hP (hYb.prodMk hHb)]
      exact congrArg (Measure.map P) (stationary_joint_shift μ t ht A hA ha hi hd h₁ h₂)
    have hAffine := ExcursionAffine.ae_affine_identity A hA ha hi hd hnot hk hki hroot
    have hev : (fun x => (step t (A 0 x) (YB x), affine t (A 0 x) (t*(perpetuity B x-1)))) =ᵐ[μ]
        (P ∘ (fun x => (YA x,perpetuity A x))) := by
      filter_upwards [hAffine] with x hx
      apply Prod.ext
      · exact (limit_eq_step ht _ (fun i => ha i x)).symm
      · change affine t (A 0 x) (t*(perpetuity B x-1)) = t*(perpetuity A x-1)
        rw [hx]
        change A 0 x*(t+t*(perpetuity B x-1)) = t*(1+A 0 x*perpetuity B x-1)
        ring
    rw [Measure.map_congr hev]
    exact he

end ExcursionJointStationarity
