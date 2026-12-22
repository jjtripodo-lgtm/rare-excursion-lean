module

public import ExcursionFreshEvolution
public import ExcursionJointStationarity
public import ExcursionManuscriptCoupling
public import ExcursionCoupling
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace ExcursionNF
open ExcursionManuscriptCoupling ExcursionFreshEvolution
open ExcursionStationaryApproximation ExcursionNonlinearStationary
open RareExcursionComposition

variable {Ω : Type*}

noncomputable def V (A : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (z : Ω × Ω) : ℝ :=
  forced (fun j => A j z.1) t (stationaryY A t z.2) n
noncomputable def W (A : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (z : Ω × Ω) : ℝ :=
  forced (fun j => A j z.1) t (t*tailX A z.2) n
noncomputable def U (A : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (z : Ω × Ω) : ℝ :=
  t * drive (fun j => A j z.1) n + RareExcursionComposition.prod (fun j => A j z.1) n * (t*tailX A z.2)

theorem measurable_V [MeasurableSpace Ω] (A : ℕ → Ω → ℝ)
    (hA : ∀ j, Measurable (A j)) (ha : ∀ j x, 0 ≤ A j x) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) : Measurable (V A t n) := by
  induction n with
  | zero => exact (limit_measurable ht _ (fun i => hA (i+1)) (fun i x => ha (i+1) x)).comp measurable_snd
  | succ n ih =>
    exact (((hA n).comp measurable_fst).mul (measurable_const.add ih)).div
      (measurable_const.add ih)

theorem measurable_tailX [MeasurableSpace Ω] (A : ℕ → Ω → ℝ)
    (hA : ∀ i, Measurable (A i)) : Measurable (tailX A) :=
  (ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval (fun i => hA (i+1)))).sub
    measurable_const

theorem measurable_W [MeasurableSpace Ω] (A : ℕ → Ω → ℝ)
    (hA : ∀ j, Measurable (A j)) (t : ℝ) (n : ℕ) : Measurable (W A t n) := by
  induction n with
  | zero => exact measurable_const.mul ((measurable_tailX A hA).comp measurable_snd)
  | succ n ih =>
    exact (((hA n).comp measurable_fst).mul (measurable_const.add ih)).div
      (measurable_const.add ih)

theorem measurable_U [MeasurableSpace Ω] (A : ℕ → Ω → ℝ)
    (hA : ∀ j, Measurable (A j)) (t : ℝ) (n : ℕ) : Measurable (U A t n) := by
  have mp (n : ℕ) : Measurable (fun z : Ω => RareExcursionComposition.prod (fun j => A j z) n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact (hA n).mul ih
  have md (n : ℕ) : Measurable (fun z : Ω => RareExcursionComposition.drive (fun j => A j z) n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact (hA n).mul (measurable_const.add ih)
  exact
    (measurable_const.mul ((md n).comp measurable_fst)).add
      (((mp n).comp measurable_fst).mul
        (measurable_const.mul ((measurable_tailX A hA).comp measurable_snd)))

/-- The actual pair of forced and affine starts has its exact stationary law after
every depth of independent fresh multipliers. -/
theorem actual_joint_nfresh [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))) {κ : ℝ} (hk : 0 < κ)
    (hki : Integrable (fun x => (A 0 x)^κ) μ) (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    Measure.map (fun z => (V A t n z,U A t n z)) (μ.prod μ) =
      Measure.map (fun x => (stationaryY A t x,t*tailX A x)) μ := by
  let s : Ω → (ℝ × ℝ) := fun x => (stationaryY A t x,t*tailX A x)
  have hs : Measurable s :=
    (limit_measurable ht _ (fun i => hA (i+1)) (fun i x => ha (i+1) x)).prodMk
      (measurable_const.mul (measurable_tailX A hA))
  let F (z : ℝ × ℝ) (a : ℝ) :=
    (a*(t+z.1)/(1+z.1), a*(t+z.2))
  have hF : Measurable (fun z : (ℝ × ℝ) × ℝ => F z.1 z.2) := by
    dsimp only [F]
    exact ((measurable_snd.mul (measurable_const.add
      (measurable_fst.comp measurable_fst))).div
      (measurable_const.add (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.mul (measurable_const.add (measurable_snd.comp measurable_fst)))
  obtain ⟨h_indep,h_inv⟩ := ExcursionJointStationarity.actual_joint_stationary μ t ht A hA ha hi hd
    hnot hk hki hroot
  have hpair : Measure.map (fun x => (s x,A 0 x)) μ = (μ.map s).prod (μ.map (A 0)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hs.aemeasurable (hA 0).aemeasurable).1 h_indep.symm
  have hstat : Measure.map (fun z : (ℝ × ℝ) × ℝ => F z.1 z.2)
      ((μ.map s).prod (μ.map (A 0))) = μ.map s := by
    rw [← hpair, Measure.map_map hF (hs.prodMk (hA 0))]
    exact h_inv
  have ev_eq (m : ℕ) (z : Ω × Ω) :
      evolve F (fun j => A j z.1) (s z.2) m = (V A t m z,U A t m z) := by
    induction m with
    | zero => simp [evolve,s,V,U,forced,drive,RareExcursionComposition.prod]
    | succ m ih =>
      rw [evolve,ih]
      apply Prod.ext
      · rfl
      · simp only [F,U,drive,RareExcursionComposition.prod]
        ring
  simpa only [ev_eq] using evolve_invariant μ μ F hF A hA hi hd s hs 0 hstat n

theorem actual_nfresh_domination [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))) {κ p : ℝ}
    (hk : 0 < κ) (hp : 0 < p) (hpk : p < κ)
    (hki : Integrable (fun x => (A 0 x)^κ) μ) (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    ∀ᵐ z ∂μ.prod μ, 0 ≤ V A t n z ∧ 0 ≤ W A t n z ∧
      V A t n z ≤ U A t n z ∧ W A t n z ≤ U A t n z := by
  obtain ⟨_,hX,hscalar⟩ := actual_scalar_inputs μ A hA ha hi hd hnot hk hp hpk hki hroot
  have h_ae : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ tailX A z.2 ∧
      stationaryY A t z.2 ≤ t*tailX A z.2 :=
    (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
      (hX.and (hscalar t ht).1)
  filter_upwards [h_ae] with z hz
  have hY0 := limit_nonneg ht _ (fun i => ha (i+1) z.2)
  have hX0 := mul_nonneg ht.1 hz.1
  refine ⟨forced_nonneg _ (fun j => ha j z.1) ht.1 hY0 n,
    forced_nonneg _ (fun j => ha j z.1) ht.1 hX0 n, ?_, ?_⟩
  · exact (forced_affine _ (fun j => ha j z.1) ht.1 hY0 n).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hz.2 (prod_nonneg _ (fun j => ha j z.1) n)))
  · exact forced_affine _ (fun j => ha j z.1) ht.1 hX0 n

end ExcursionNF
