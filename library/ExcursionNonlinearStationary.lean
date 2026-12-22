module

public import ExcursionStationaryApproximation
public import ExcursionAffineDistribution

@[expose] public section

open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
namespace ExcursionNonlinearStationary
open ExcursionStationaryApproximation ExcursionPerpetuityAtRoot

noncomputable def pull (t : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n+1, A => step t (A 0) (pull t n (fun i => A (i+1)))

noncomputable def limit (t : ℝ) (A : ℕ → ℝ) : ℝ := ⨆ n, pull t n A

theorem step_mono_nonneg {t a x y : ℝ} (ht : t ≤ 1) (ha : 0 ≤ a)
    (hx : 0 ≤ x) (hxy : x ≤ y) : step t a x ≤ step t a y := by
  have hy := hx.trans hxy
  have h1 : 0 ≤ 1-t := by linarith
  have h2 : 0 ≤ (1+x)*(1+y) := by positivity
  have h := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha h1) (sub_nonpos.mpr hxy)) h2
  rw [← step_difference hx hy] at h
  exact sub_nonpos.mp h

theorem pull_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (A : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ A i) : 0 ≤ pull t n A := by
  induction n generalizing A with
  | zero => simp [pull]
  | succ n ih => exact step_nonneg ht (ha 0) (ih _ (fun i => ha (i+1)))

theorem pull_mono {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (A : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ A i) : Monotone (fun n => pull t n A) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing A with
  | zero => exact pull_nonneg ht.1 1 A ha
  | succ n ih =>
      exact step_mono_nonneg ht.2 (ha 0) (pull_nonneg ht.1 _ _ (fun i => ha (i+1)))
        (ih _ (fun i => ha (i+1)))

theorem pull_le_head {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) (A : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ A i) : pull t n A ≤ A 0 := by
  cases n with
  | zero => exact ha 0
  | succ n =>
      have H := pull_nonneg ht.1 n (fun i => A (i+1)) (fun i => ha (i+1))
      change step t (A 0) (pull t n (fun i => A (i+1))) ≤ A 0
      unfold step
      exact (div_le_iff₀ (by linarith)).2
        (mul_le_mul_of_nonneg_left (add_le_add_left ht.2 _) (ha 0))

theorem pull_tendsto {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (A : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ A i) : Tendsto (fun n => pull t n A) atTop (𝓝 (limit t A)) :=
  tendsto_atTop_ciSup (pull_mono ht A ha) ⟨A 0, fun _ ⟨n,hn⟩ => hn ▸ pull_le_head ht n A ha⟩

theorem limit_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (A : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ A i) : 0 ≤ limit t A :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds (pull_tendsto ht A ha) (fun n => pull_nonneg ht.1 n A ha)

theorem limit_eq_step {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (A : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ A i) :
    limit t A = step t (A 0) (limit t (fun i => A (i+1))) := by
  let B : ℕ → ℝ := fun i => A (i+1)
  have hB : ∀ i, 0 ≤ B i := fun i => ha (i+1)
  have hA := pull_tendsto ht A ha
  have hs : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have h1 := hA.comp hs
  have hcont : ContinuousAt (step t (A 0)) (limit t B) := by
    unfold step
    exact ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
      (continuousAt_const.add continuousAt_id) (show (1:ℝ)+limit t B ≠ 0 by linarith [limit_nonneg ht B hB]))
  have h2 := hcont.tendsto.comp (pull_tendsto ht B hB)
  exact tendsto_nhds_unique h1 h2

theorem pull_measurable {Ω : Type*} [MeasurableSpace Ω]
    (t : ℝ) (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (n : ℕ) :
    Measurable (fun x => pull t n (fun i => A i x)) := by
  induction n generalizing A with
  | zero => exact measurable_const
  | succ n ih =>
      have h := ih (fun i => A (i+1)) (fun i => hA (i+1))
      exact ((hA 0).mul (measurable_const.add h)).div (measurable_const.add h)

theorem limit_measurable {Ω : Type*} [MeasurableSpace Ω]
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i))
    (ha : ∀ i x, 0 ≤ A i x) : Measurable (fun x => limit t (fun i => A i x)) :=
  measurable_of_tendsto_metrizable (fun n => pull_measurable t A hA n)
    (tendsto_pi_nhds.2 (fun x => pull_tendsto ht _ (fun i => ha i x)))


theorem pull_congr (t : ℝ) (n : ℕ) (A B : ℕ → ℝ)
    (h : ∀ i < n, A i = B i) : pull t n A = pull t n B := by
  induction n generalizing A B with
  | zero => rfl
  | succ n ih =>
      rw [pull,pull,h 0 (Nat.zero_lt_succ n)]
      rw [ih _ _ (fun i hi => h (i+1) (Nat.succ_lt_succ hi))]

theorem prefix_map_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (t : ℝ) (A B : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i))
    (hB : ∀ i, Measurable (B i)) (iA : iIndepFun A μ) (iB : iIndepFun B μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (B i) μ) (n : ℕ) :
    Measure.map (fun x => pull t n (fun i => A i x)) μ =
      Measure.map (fun x => pull t n (fun i => B i x)) μ := by
  let extend (v : Fin n → ℝ) (i : ℕ) : ℝ := if h : i<n then v ⟨i,h⟩ else 0
  let P (v : Fin n → ℝ) := pull t n (extend v)
  have hP : Measurable P := by
    apply pull_measurable
    intro i
    by_cases h : i<n
    · simpa [extend,h] using
        (measurable_pi_apply (⟨i,h⟩ : Fin n) : Measurable (fun v : Fin n → ℝ => v ⟨i,h⟩))
    · simp [h]
  have hcom (C : ℕ → Ω → ℝ) : P ∘ (fun x (i : Fin n) => C i x) =
      fun x => pull t n (fun i => C i x) := by
    funext x
    exact pull_congr t n _ _ (fun i hi => by simp [extend,hi])
  rw [← hcom A, ← hcom B, ← Measure.map_map hP (Measurable.of_eval (fun i : Fin n => hA i)),
    ← Measure.map_map hP (Measurable.of_eval (fun i : Fin n => hB i))]
  rw [iIndepFun.map_fun_eq_pi_map (fun i : Fin n => (hA i).aemeasurable) (iA.precomp Fin.val_injective),
    iIndepFun.map_fun_eq_pi_map (fun i : Fin n => (hB i).aemeasurable) (iB.precomp Fin.val_injective)]
  simp only [hd]

theorem nonlinear_shift_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ) :
    Measure.map (fun x => limit t (fun i => A i x)) μ =
      Measure.map (fun x => limit t (fun i => A (i+1) x)) μ := by
  let B : ℕ → Ω → ℝ := fun i => A (i+1)
  have hB : ∀ i, Measurable (B i) := fun i => hA (i+1)
  have hb : ∀ i x, 0 ≤ B i x := fun i x => ha (i+1) x
  refine ExcursionAffine.map_limits_eq_of_same_prefix_laws
    (fun n x => pull t n (fun i => A i x)) (fun n x => pull t n (fun i => B i x))
    _ _ (pull_measurable t A hA) (pull_measurable t B hB)
    (limit_measurable ht A hA ha) (limit_measurable ht B hB hb)
    (fun x => pull_mono ht _ (fun i => ha i x)) (fun x => pull_mono ht _ (fun i => hb i x))
    (.of_forall (fun x => pull_tendsto ht _ (fun i => ha i x)))
    (.of_forall (fun x => pull_tendsto ht _ (fun i => hb i x))) ?_
  exact prefix_map_eq μ t A B hA hB hi (hi.precomp (fun a b h => by omega))
    (fun i => (hd i).trans (hd (i+1)).symm)

theorem stationary_nonlinear_distribution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ) :
    Measure.map (fun x => step t (A 0 x) (limit t (fun i => A (i+1) x))) μ =
      Measure.map (fun x => limit t (fun i => A (i+1) x)) μ := by
  have he : (fun x => step t (A 0 x) (limit t (fun i => A (i+1) x))) =
      fun x => limit t (fun i => A i x) := by
    funext x
    exact (limit_eq_step ht _ (fun i => ha i x)).symm
  rw [he]
  exact nonlinear_shift_law μ ht A hA ha hi hd


theorem head_independent_nonlinear_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x) (hi : iIndepFun A μ) :
    IndepFun (A 0) (fun x => limit t (fun i => A (i+1) x)) μ := by
  let S : Set ℕ := {0}
  let T : Set ℕ := {i | 0 < i}
  have disj : Disjoint S T := by simp [S,T,Set.disjoint_singleton_left]
  have h := iIndepFun.indepFun_set S T disj hi hA
  let z : S := ⟨0, by simp [S]⟩
  let f : (S → ℝ) → ℝ := fun a => a z
  let g : (T → ℝ) → ℝ := fun a => limit t (fun i => max 0 (a ⟨i+1, Nat.zero_lt_succ i⟩))
  have hf : Measurable f := measurable_pi_apply z
  have hg : Measurable g := limit_measurable ht _ (fun i =>
    measurable_const.max (measurable_pi_apply (⟨i+1,Nat.zero_lt_succ i⟩ : T))) (fun _ _ => le_max_left _ _)
  have he : (fun x => g (fun i : T => A i.val x)) = fun x => limit t (fun i => A (i+1) x) := by
    funext x
    dsimp [g]
    simp only [max_eq_right (ha _ _)]
  rw [← he]
  exact h.comp hf hg

theorem affine_prefix_rec (A : ℕ → ℝ) (n : ℕ) :
    partialSum (fun (i : ℕ) (_ : Unit) => A i) (n+1) () =
      1 + A 0 * partialSum (fun (i : ℕ) (_ : Unit) => A (i+1)) n () := by
  unfold partialSum
  rw [Finset.sum_range_succ']
  simp only [Finset.prod_range_succ', Finset.prod_range_zero, ← Finset.mul_sum, add_comm, mul_comm]

theorem pull_le_affine_prefix {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (A : ℕ → ℝ) (ha : ∀ i, 0 ≤ A i) (n : ℕ) :
    pull t n A ≤ t*(partialSum (fun (i : ℕ) (_ : Unit) => A i) (n+1) ()-1) := by
  induction n generalizing A with
  | zero => simp [pull, partialSum]
  | succ n ih =>
      let B : ℕ → ℝ := fun i => A (i+1)
      let y := pull t n B
      have hy : 0 ≤ y := pull_nonneg ht.1 _ B (fun i => ha (i+1))
      have hb := ih B (fun i => ha (i+1))
      change step t (A 0) y ≤ _
      rw [affine_prefix_rec]
      have hden : 0 < 1+y := by linarith
      have hdiff : 0 ≤ A 0*(t+y)*y := mul_nonneg (mul_nonneg (ha 0) (add_nonneg ht.1 hy)) hy
      calc
        _ ≤ A 0*(t+y) := (div_le_iff₀ hden).2 (by nlinarith only [hdiff])
        _ ≤ A 0 * (t+t*(partialSum (fun (i : ℕ) (_ : Unit) => B i) (n+1) ()-1)) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hb t) (ha 0)
        _ = _ := by simp only [B]; ring

theorem limit_affine_domination {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hn : ¬ (A 0 =ᵐ[μ] fun _ => (1:ℝ))) {k : ℝ} (hk : 0 < k)
    (hki : Integrable (fun x => A 0 x ^ k) μ) (hroot : (∫ x, A 0 x ^ k ∂μ) = 1) :
    ∀ᵐ x ∂μ, limit t (fun i => A i x) ≤ t * (perpetuity A x - 1) := by
  filter_upwards [prefix_ae_tendsto A hA ha hi hd hn hk hki hroot] with x hx
  have h2 := (tendsto_const_nhds (x := t)).mul
    ((hx.comp (tendsto_add_atTop_nat 1)).sub (tendsto_const_nhds (x := (1:ℝ))))
  exact le_of_tendsto_of_tendsto' (pull_tendsto ht _ (fun i => ha i x)) h2 (fun n =>
    pull_le_affine_prefix ht _ (fun i => ha i x) n)


theorem stationary_coboundary {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (H : ℝ → ℝ) (hH : Measurable H) (b : ℝ)
    (hI : Integrable (fun x => H (limit t (fun i => A (i+1) x))) μ)
    (hlog : Integrable (fun x => Real.log (1+limit t (fun i => A (i+1) x))) μ) :
    (∫ x, Real.log (1+limit t (fun i => A (i+1) x)) ∂μ) =
      b + ∫ x, (Real.log (1+limit t (fun i => A (i+1) x)) +
        H (step t (A 0 x) (limit t (fun i => A (i+1) x))) -
        H (limit t (fun i => A (i+1) x)) - b) ∂μ := by
  let Y : Ω → ℝ := fun x => limit t (fun i => A (i+1) x)
  let Z : Ω → ℝ := fun x => step t (A 0 x) (Y x)
  have hY := limit_measurable ht (fun i => A (i+1))
    (fun i => hA (i+1)) (fun i x => ha (i+1) x)
  have hZ : Measurable Z := ((hA 0).mul (measurable_const.add hY)).div (measurable_const.add hY)
  have hmap : Measure.map Z μ = Measure.map Y μ :=
    stationary_nonlinear_distribution μ ht A hA ha hi hd
  have hZI : Integrable (fun x => H (Z x)) μ := by
    apply (integrable_map_measure hH.aestronglyMeasurable hZ.aemeasurable).mp
    rw [hmap]
    exact (integrable_map_measure hH.aestronglyMeasurable hY.aemeasurable).mpr hI
  have hE : (∫ x, H (Z x) ∂μ) = ∫ x, H (Y x) ∂μ := by
    rw [← integral_map hZ.aemeasurable hH.aestronglyMeasurable, hmap,
      integral_map hY.aemeasurable hH.aestronglyMeasurable]
  change (∫ x, Real.log (1+Y x) ∂μ) =
    b + ∫ x, (Real.log (1+Y x) + H (Z x) - H (Y x) - b) ∂μ
  change Integrable (fun x => Real.log (1+Y x)) μ at hlog
  change Integrable (fun x => H (Y x)) μ at hI
  have h₁ := integral_sub ((hlog.add hZI).sub hI) (integrable_const (μ := μ) b)
  have h₂ := integral_sub (hlog.add hZI) hI
  have h₃ := integral_add hlog hZI
  simp only [Pi.add_apply, Pi.sub_apply] at h₁ h₂ h₃
  rw [h₁, h₂, h₃, hE]
  simp


theorem fresh_corrector_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (H : ℝ → ℝ) (hH : Measurable H)
    (hI : Integrable (fun x => H (limit t (fun i => A (i+1) x))) μ) :
    let Y : Ω → ℝ := fun x => limit t (fun i => A (i+1) x)
    (∫ y, (∫ a, H (step t a y) ∂(Measure.map (A 0) μ)) ∂(Measure.map Y μ)) =
      ∫ x, H (Y x) ∂μ := by
  dsimp only
  let Y : Ω → ℝ := fun x => limit t (fun i => A (i+1) x)
  let Z : Ω → ℝ := fun x => step t (A 0 x) (Y x)
  let f : ℝ × ℝ → ℝ := fun z => H (step t z.2 z.1)
  have hY : Measurable Y := limit_measurable ht (fun i => A (i+1))
    (fun i => hA (i+1)) (fun i x => ha (i+1) x)
  have hZ : Measurable Z := ((hA 0).mul (measurable_const.add hY)).div (measurable_const.add hY)
  have hpair : Measurable (fun x => (Y x, A 0 x)) := hY.prodMk (hA 0)
  have hf : Measurable f := hH.comp ((measurable_snd.mul (measurable_const.add measurable_fst)).div
    (measurable_const.add measurable_fst))
  have hmap : Measure.map Z μ = Measure.map Y μ :=
    stationary_nonlinear_distribution μ ht A hA ha hi hd
  have hind : IndepFun (A 0) Y μ := head_independent_nonlinear_tail μ ht A hA ha hi
  have hpp := IndepFun.map_prod_eq_prod_map_map hY.aemeasurable (hA 0).aemeasurable hind.symm
  have hfI : Integrable f ((Measure.map Y μ).prod (Measure.map (A 0) μ)) := by
    rw [← hpp]
    apply (integrable_map_measure hf.aestronglyMeasurable hpair.aemeasurable).mpr
    change Integrable (fun x => H (Z x)) μ
    apply (integrable_map_measure hH.aestronglyMeasurable hZ.aemeasurable).mp
    rw [hmap]
    exact (integrable_map_measure hH.aestronglyMeasurable hY.aemeasurable).mpr hI
  change (∫ y, (∫ a, f (y,a) ∂(Measure.map (A 0) μ)) ∂(Measure.map Y μ)) = _
  rw [← integral_prod f hfI, ← hpp, integral_map hpair.aemeasurable hf.aestronglyMeasurable]
  change (∫ x, H (Z x) ∂μ) = _
  rw [← integral_map hZ.aemeasurable hH.aestronglyMeasurable, hmap,
      integral_map hY.aemeasurable hH.aestronglyMeasurable]

end ExcursionNonlinearStationary
