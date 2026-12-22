module

public import RareExcursionStatements
public import RareNullOriginalWord
public import RareShellSupport
public import RareGaussianCoefficientPositive
public import RareGaussianStandardization
public import RareCompareRiskLimit
public import ExcursionAllRoots
public import RareRawHeavyEntropy
public import RareRawCriticalEmission
public import RareRawRegularEntropy
public import RareRawHeavyPoissonExperiment
public import RareRawAnyHGaussianEndpoints
public import RareRawGaussianMinimax
public import RareRawGaussianAllExposure
public import RareOriginalHeavyExtreme

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory

/-! Independent specification of the detection theorem: uniform two-way comparison of the
observed hidden-burst experiment with its Poisson or Gaussian limit, and the limiting
minimum testing error. Every definition is stated here from Mathlib alone, in one namespace,
so that no name is shared with the proof library. -/

namespace RareExcursionDetectorSpec
section uniqueness
variable {ι : Type*} [Fintype ι]

private theorem cube_ext {P P' : Measure (ι → Icc (0:ℝ) 1)} [IsFiniteMeasure P] [IsFiniteMeasure P']
    (h : ∀ t : ι → ℕ, (∫ x, ∏ i, (x i : ℝ)^(t i) ∂P) = ∫ x, ∏ i, (x i : ℝ)^(t i) ∂P') : P = P' := by
  let c (i : ι) : BoundedContinuousFunction (ι → Icc (0:ℝ) 1) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x => (x i : ℝ), by fun_prop⟩
  let φ : MvPolynomial ι ℝ →ₐ[ℝ] BoundedContinuousFunction (ι → Icc (0:ℝ) 1) ℝ := MvPolynomial.aeval c
  let A : StarSubalgebra ℝ (BoundedContinuousFunction (ι → Icc (0:ℝ) 1) ℝ) :=
    { φ.range with
      star_mem' := fun {f} hf => by
        have : star f = f := by ext x; simp
        rw [this]; exact hf }
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℝ) (A := A) ?_ ?_
  · intro x y hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    refine ⟨fun z => (z i : ℝ), ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℝ (c i),
      ⟨c i, ⟨MvPolynomial.X i, MvPolynomial.aeval_X c i⟩, rfl⟩, rfl⟩, fun e => hi (Subtype.ext e)⟩
  · rintro g ⟨p, rfl⟩
    change (∫ x, φ p x ∂P) = ∫ x, φ p x ∂P'
    induction p using MvPolynomial.induction_on' with
    | monomial t a =>
      have e : ∀ x, φ (MvPolynomial.monomial t a) x = a*∏ i, (x i : ℝ)^(t i) := by
        intro x
        change (MvPolynomial.aeval c (MvPolynomial.monomial t a)) x = _
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
        simp [c]
      simp_rw [e, integral_const_mul]
      rw [h t]
    | add p q hp hq =>
      simp only [map_add, FunLike.coe_add, Pi.add_apply]
      rw [integral_add ((φ p).integrable _) ((φ q).integrable _),
        integral_add ((φ p).integrable _) ((φ q).integrable _), hp, hq]

private noncomputable def squash (A : ι → Set ℝ) (m : Measure ℝ) (i : ι) : Icc (0:ℝ) 1 :=
  ⟨Real.exp (-(m (A i)).toReal), (Real.exp_pos _).le,
    Real.exp_le_one_iff.2 (neg_nonpos.2 ENNReal.toReal_nonneg)⟩

omit [Fintype ι] in
private theorem squash_measurable {A : ι → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) :
    Measurable (squash A) := by
  refine measurable_pi_iff.2 fun i => Measurable.subtype_mk ?_
  exact (Measure.measurable_coe (hA i)).ennreal_toReal.neg.exp

private theorem moments_squash {N : Measure (Measure ℝ)} {Λ : Measure ℝ} (hN : IsPoissonLaw N Λ)
    {A : ι → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) {s : ℝ} (hs : 0 < s) (hAs : ∀ i, A i ⊆ Ioi s)
    (t : ι → ℕ) :
    (∫ m, ∏ i, (squash A m i : ℝ)^(t i) ∂N) =
      Real.exp (∫ x, (Real.exp (-(∑ i, (A i).indicator (fun _ => (t i : ℝ)) x))-1) ∂Λ) := by
  obtain ⟨_, hmass, _, _, hlap⟩ := hN
  have mf : Measurable (fun x => ∑ i, (A i).indicator (fun _ => (t i : ℝ)) x) :=
    Finset.measurable_sum _ fun i _ => measurable_const.indicator (hA i)
  have f0 : ∀ x i, 0 ≤ (A i).indicator (fun _ => (t i : ℝ)) x := fun x i =>
    indicator_nonneg (fun _ _ => Nat.cast_nonneg _) x
  have fbd : ∃ M : ℝ, ∀ x, (∑ i, (A i).indicator (fun _ => (t i : ℝ)) x) ≤ M := by
    refine ⟨∑ i, (t i : ℝ), fun x => Finset.sum_le_sum fun i _ => ?_⟩
    exact indicator_le_self' (fun _ _ => Nat.cast_nonneg _) _
  rw [← hlap _ mf (fun x => Finset.sum_nonneg fun i _ => f0 x i) fbd s hs
    (fun x hx => Finset.sum_eq_zero fun i _ => indicator_of_notMem
      (fun h => absurd (hAs i h) (not_lt.2 hx)) _)]
  refine integral_congr_ae (hmass.mono fun m hm => ?_)
  have hfin : ∀ i, m (A i) ≠ ∞ := fun i => ((measure_mono (hAs i)).trans_lt (hm.2 s hs)).ne
  have e : (∫⁻ x, ENNReal.ofReal (∑ i, (A i).indicator (fun _ => (t i : ℝ)) x) ∂m) =
      ∑ i, (t i : ℝ≥0∞)*m (A i) := by
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => f0 _ i)]
    rw [lintegral_finsetSum _ (fun i _ => (measurable_const.indicator (hA i)).ennreal_ofReal)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← lintegral_indicator_const (hA i)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A i <;> simp [hx]
  change (∏ i, (Real.exp (-(m (A i)).toReal))^(t i)) =
    Real.exp (-(∫⁻ x, ENNReal.ofReal (∑ i, (A i).indicator (fun _ => (t i : ℝ)) x) ∂m).toReal)
  rw [e, ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hfin i)),
    ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.exp_nat_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  congr 1; ring

private theorem truncated_ext {N N' : Measure (Measure ℝ)} {Λ : Measure ℝ} (hN : IsPoissonLaw N Λ)
    (hN' : IsPoissonLaw N' Λ) {A : ι → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) {s : ℝ} (hs : 0 < s)
    (hAs : ∀ i, A i ⊆ Ioi s) :
    N.map (fun m i => m (A i)) = N'.map (fun m i => m (A i)) := by
  have := hN.1
  have := hN'.1
  have mZ := squash_measurable hA
  have hZ : N.map (squash A) = N'.map (squash A) := by
    have : IsProbabilityMeasure (N.map _) :=
      (Measure.isProbabilityMeasure_map_iff mZ.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (N'.map _) :=
      (Measure.isProbabilityMeasure_map_iff mZ.aemeasurable).2 inferInstance
    refine cube_ext fun t => ?_
    have mp : Measurable (fun x : ι → Icc (0:ℝ) 1 => ∏ i, (x i : ℝ)^(t i)) := by fun_prop
    rw [integral_map mZ.aemeasurable mp.aestronglyMeasurable,
      integral_map mZ.aemeasurable mp.aestronglyMeasurable, moments_squash hN hA hs hAs t,
      moments_squash hN' hA hs hAs t]
  let ψ (x : ι → Icc (0:ℝ) 1) (i : ι) : ℝ≥0∞ := ENNReal.ofReal (-Real.log (x i))
  have mψ : Measurable ψ := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (measurable_subtype_coe.comp (measurable_pi_apply i)).log.neg.ennreal_ofReal
  have back {M : Measure (Measure ℝ)} (hM : IsPoissonLaw M Λ) :
      M.map (fun m i => m (A i)) = (M.map (squash A)).map ψ := by
    rw [Measure.map_map mψ mZ]
    refine Measure.map_congr (hM.2.1.mono fun m hm => ?_)
    funext i
    change m (A i) = ENNReal.ofReal (-Real.log (Real.exp (-(m (A i)).toReal)))
    rw [Real.log_exp, neg_neg, ENNReal.ofReal_toReal
      ((measure_mono (hAs i)).trans_lt (hm.2 s hs)).ne]
  rw [back hN, back hN', hZ]

private theorem marginal_ext {N N' : Measure (Measure ℝ)} {Λ : Measure ℝ} (hN : IsPoissonLaw N Λ)
    (hN' : IsPoissonLaw N' Λ) {S : ι → Set ℝ} (hS : ∀ i, MeasurableSet (S i)) :
    N.map (fun m i => m (S i)) = N'.map (fun m i => m (S i)) := by
  have := hN.1
  have := hN'.1
  let cut (j : ℕ) (i : ι) : Set ℝ := S i ∩ Ioi (1/((j:ℝ)+1))
  have mcut (j i) : MeasurableSet (cut j i) := (hS i).inter measurableSet_Ioi
  have mV {T : ι → Set ℝ} (hT : ∀ i, MeasurableSet (T i)) :
      Measurable (fun (m : Measure ℝ) i => m (T i)) :=
    measurable_pi_iff.2 fun i => Measure.measurable_coe (hT i)
  have : IsProbabilityMeasure (N.map _) :=
    (Measure.isProbabilityMeasure_map_iff (mV hS).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (N'.map _) :=
    (Measure.isProbabilityMeasure_map_iff (mV hS).aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have mf : Measurable f := f.continuous.measurable
  have lim {M : Measure (Measure ℝ)} (hM : IsPoissonLaw M Λ) :
      Tendsto (fun j => ∫ v, f v ∂M.map (fun m i => m (cut j i))) atTop
        (𝓝 (∫ v, f v ∂M.map (fun m i => m (S i)))) := by
    have := hM.1
    simp_rw [fun j => integral_map (mV (mcut j)).aemeasurable (μ := M) mf.aestronglyMeasurable]
    rw [integral_map (mV hS).aemeasurable mf.aestronglyMeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun j => (mf.comp (mV (mcut j))).aestronglyMeasurable) (integrable_const _)
      (fun j => ae_of_all _ fun m => f.norm_coe_le_norm _) (hM.2.1.mono fun m hm => ?_)
    refine (f.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    have hmono : Monotone (fun j => cut j i) := fun j k hjk => inter_subset_inter_right _
      (Ioi_subset_Ioi (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hjk)))
    have hU : (⋃ j, cut j i) = S i ∩ Ioi 0 := by
      ext x
      simp only [cut, mem_iUnion, mem_inter_iff, mem_Ioi]
      constructor
      · rintro ⟨j, hx, hj⟩
        exact ⟨hx, lt_trans (by positivity) hj⟩
      · rintro ⟨hx, h0⟩
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt h0
        exact ⟨j, hx, hj⟩
    have hE : m (S i ∩ Ioi 0) = m (S i) := by
      refine le_antisymm (measure_mono inter_subset_left) ?_
      calc m (S i) ≤ m ((S i ∩ Ioi 0) ∪ Iic 0) := measure_mono fun x hx =>
            (lt_or_ge 0 x).elim (fun h => Or.inl ⟨hx, h⟩) Or.inr
        _ ≤ m (S i ∩ Ioi 0) + m (Iic 0) := measure_union_le _ _
        _ = _ := by rw [hm.1, add_zero]
    rw [← hE, ← hU]
    exact tendsto_measure_iUnion_atTop hmono
  refine tendsto_nhds_unique (lim hN) ?_
  have e (j : ℕ) := truncated_ext hN hN' (mcut j) (s := 1/((j:ℝ)+1)) (by positivity)
    (fun _ => inter_subset_right)
  simp_rw [e]
  exact lim hN'

end uniqueness

theorem poissonLaw_unique : PoissonLawUnique := by
  intro Λ N N' _ _ hN hN'
  have := hN.1
  have := hN'.1
  let Φ (m : Measure ℝ) (s : {s : Set ℝ // MeasurableSet s}) : ℝ≥0∞ := m s
  have mΦ : Measurable Φ := measurable_pi_iff.2 fun s => Measure.measurable_coe s.2
  have hΦ : N.map Φ = N'.map Φ := by
    have : IsProbabilityMeasure (N.map _) :=
      (Measure.isProbabilityMeasure_map_iff mΦ.aemeasurable).2 inferInstance
    refine IsProjectiveLimit.unique (P := fun J => (N.map Φ).map J.restrict) (fun _ => rfl) fun J => ?_
    change (N'.map Φ).map J.restrict = (N.map Φ).map J.restrict
    rw [Measure.map_map (Finset.measurable_restrict J) mΦ,
      Measure.map_map (Finset.measurable_restrict J) mΦ]
    exact (marginal_ext hN hN' (S := fun s : J => (s : {s : Set ℝ // MeasurableSet s}).1)
      fun s => s.1.2).symm
  refine Measure.ext fun A hA => ?_
  have hle : (inferInstance : MeasurableSpace (Measure ℝ)) ≤ MeasurableSpace.comap Φ inferInstance := by
    refine iSup₂_le fun s hs => ?_
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨(fun v => v ⟨s, hs⟩) ⁻¹' B, measurable_pi_apply _ hB, rfl⟩
  obtain ⟨B, hB, rfl⟩ := hle A hA
  rw [← Measure.map_apply mΦ hB, ← Measure.map_apply mΦ hB, hΦ]

end RareExcursionDetectorSpec

namespace RareExcursionDetectorSpec
universe u
variable {Y : Type u} [MeasurableSpace Y]

private def glue (n : ℕ) (z : Y × (Fin n → Y)) : Fin (n+1) → Y :=
  fun i => Fin.cases (motive := fun _ => Y) z.1 z.2 i

private theorem glue_measurable (n : ℕ) : Measurable (glue (Y := Y) n) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

omit [MeasurableSpace Y] in
private theorem coordinate_succ (n : ℕ) :
    (coordinate (n+1) : Word Y (n+1) → Fin (n+1) → Y) =
      fun w : Y × Word Y n => glue n (Prod.map id (coordinate n) w) := rfl

private theorem coordinate_measurable : ∀ n : ℕ, Measurable (coordinate n : Word Y n → Fin n → Y)
  | 0 => measurable_pi_iff.2 fun i => i.elim0
  | n+1 => (glue_measurable n).comp (measurable_id.prodMap (coordinate_measurable n))

private theorem native_succ (n : ℕ) :
    (RareWordCoordinates.wordEquiv (Y := Y) (n+1) : RareRawRN.Word Y (n+1) → Fin (n+1) → Y) =
      fun w : Y × RareRawRN.Word Y n =>
        glue n (Prod.map id (RareWordCoordinates.wordEquiv (Y := Y) n) w) := by
  funext w i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

private instance conditional_sfinite (p : Bool → Bool → ℝ≥0∞) (μ ν : Measure Y) [SFinite μ]
    [SFinite ν] : ∀ (n : ℕ) (s : Bool), SFinite (conditionalLaw p μ ν n s)
  | 0, _ => inferInstanceAs (SFinite (Measure.dirac (PUnit.unit : PUnit.{u+1})))
  | n+1, s => by
    have := conditional_sfinite p μ ν n false
    have := conditional_sfinite p μ ν n true
    exact inferInstanceAs (SFinite (p s false • μ.prod (conditionalLaw p μ ν n false) +
      p s true • ν.prod (conditionalLaw p μ ν n true)))

private instance native_sfinite (p : Bool → Bool → ℝ≥0∞) (μ ν : Measure Y) [SFinite μ]
    [SFinite ν] : ∀ (n : ℕ) (s : Bool), SFinite (RareRawRN.rawWord p μ ν n s)
  | 0, _ => inferInstanceAs (SFinite (Measure.dirac (PUnit.unit : PUnit.{u+1})))
  | n+1, s => by
    have := native_sfinite p μ ν n false
    have := native_sfinite p μ ν n true
    exact inferInstanceAs (SFinite (p s false • μ.prod (RareRawRN.rawWord p μ ν n false) +
      p s true • ν.prod (RareRawRN.rawWord p μ ν n true)))

private theorem step_map {W : Type u} [MeasurableSpace W] (n : ℕ) (μ : Measure Y) [SFinite μ]
    (ρ : Measure W) [SFinite ρ] (f : W → Fin n → Y) (hf : Measurable f) :
    (μ.prod ρ).map (fun w => glue n (Prod.map id f w)) = (μ.prod (ρ.map f)).map (glue n) := by
  change (μ.prod ρ).map (glue n ∘ Prod.map id f) = _
  rw [← Measure.map_map (glue_measurable n) (measurable_id.prodMap hf),
    ← Measure.map_prod_map μ ρ measurable_id hf, Measure.map_id]

private theorem conditional_eq (p : Bool → Bool → ℝ≥0∞) (μ ν : Measure Y) [SFinite μ]
    [SFinite ν] : ∀ (n : ℕ) (s : Bool),
    (conditionalLaw p μ ν n s).map (coordinate n) =
      (RareRawRN.rawWord p μ ν n s).map (RareWordCoordinates.wordEquiv n)
  | 0, _ => by
    have h₁ : (Measure.dirac (PUnit.unit : PUnit.{u+1})).map (coordinate (Y := Y) 0) =
        Measure.dirac (coordinate (Y := Y) 0 PUnit.unit) :=
      Measure.map_dirac' (coordinate_measurable (Y := Y) 0) _
    have h₂ : (Measure.dirac (PUnit.unit : PUnit.{u+1})).map (RareWordCoordinates.wordEquiv (Y := Y) 0) =
        Measure.dirac (RareWordCoordinates.wordEquiv (Y := Y) 0 PUnit.unit) :=
      Measure.map_dirac' (RareWordCoordinates.wordEquiv (Y := Y) 0).measurable _
    exact h₁.trans ((congrArg Measure.dirac (Subsingleton.elim _ _)).trans h₂.symm)
  | n+1, s => by
    have hm : Measurable (fun w : Y × Word Y n => glue n (Prod.map id (coordinate n) w)) :=
      coordinate_measurable (n+1)
    have hw := (RareWordCoordinates.wordEquiv (Y := Y) n).measurable
    have hm' : Measurable (fun w : Y × RareRawRN.Word Y n =>
        glue n (Prod.map id (RareWordCoordinates.wordEquiv (Y := Y) n) w)) :=
      (glue_measurable n).comp (measurable_id.prodMap hw)
    rw [coordinate_succ, native_succ]
    change (p s false • μ.prod (conditionalLaw p μ ν n false) +
      p s true • ν.prod (conditionalLaw p μ ν n true)).map _ =
      (p s false • μ.prod (RareRawRN.rawWord p μ ν n false) +
      p s true • ν.prod (RareRawRN.rawWord p μ ν n true)).map _
    rw [Measure.map_add _ _ hm, Measure.map_add _ _ hm', Measure.map_smul, Measure.map_smul,
      Measure.map_smul, Measure.map_smul,
      step_map n μ _ _ (coordinate_measurable n), step_map n ν _ _ (coordinate_measurable n),
      step_map n μ _ _ hw, step_map n ν _ _ hw,
      conditional_eq p μ ν n false, conditional_eq p μ ν n true] <;>
      first | exact hm.aemeasurable | exact hm'.aemeasurable

private theorem transition_eq (a q : ℝ) : transition a q = RareRawRN.transition a q := by
  funext s t; cases s <;> cases t <;> rfl

private theorem stationary_eq (a q : ℝ) : stationary a q = RareRawRN.stationary a q := by
  funext s; cases s <;> rfl

theorem observationLaw_eq (μ ν : Measure Y) [SFinite μ] [SFinite ν] (q a : ℝ) (N : ℕ) :
    observationLaw μ ν q a N = RarePhysicalFamilyApprox.originalObservationLaw μ ν q a N := by
  funext h
  unfold observationLaw RarePhysicalFamilyApprox.originalObservationLaw RareRawRN.observedWord
  rw [Measure.map_add _ _ (coordinate_measurable N),
    Measure.map_add _ _ (RareWordCoordinates.wordEquiv (Y := Y) N).measurable,
    Measure.map_smul, Measure.map_smul, Measure.map_smul, Measure.map_smul,
    conditional_eq, conditional_eq, transition_eq, stationary_eq] <;>
    first
    | exact (coordinate_measurable N).aemeasurable
    | exact (RareWordCoordinates.wordEquiv (Y := Y) N).measurable.aemeasurable

theorem minimaxError_eq {X Θ : Type*} [MeasurableSpace X] (Q : Measure X) (P : Θ → Measure X) :
    minimaxError Q P = RareRandomizedRiskTransfer.value Q P := rfl

theorem withinLeCam_eq {Θ X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P : Θ → Measure X) (Q : Θ → Measure Z) (B : Set Θ) (ε : ℝ) :
    withinLeCam P Q B ε = RareSequenceComparison.compare P Q B ε := rfl
end RareExcursionDetectorSpec

namespace RareExcursionDetectorPublished
universe u
open RareExcursionDetectorSpec RareStationaryStripBounds RarePhysicalFamilyApprox
open RareSequenceComparison RareRandomizedRiskTransfer

section bridge
variable {Y : Type u} [MeasurableSpace Y]

private theorem ratio_facts {μ ν : Measure Y} [IsProbabilityMeasure ν] {r : Y → ℝ}
    (h : IsLikelihoodRatio μ ν r) : Integrable r μ ∧ (∫ y, r y ∂μ) = 1 := by
  obtain ⟨mr, hr, hν⟩ := h
  have hl : (∫⁻ y, ENNReal.ofReal (r y) ∂μ) = 1 := by
    have := congrArg (fun ρ : Measure Y => ρ univ) hν
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] using this
  have hi : Integrable r μ := by
    refine ⟨mr.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hr), hl]
    exact ENNReal.one_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hr) mr.aestronglyMeasurable, hl]
  rfl

private theorem on_tape (μ : Measure Y) [IsProbabilityMeasure μ] {g : Y → ℝ} (mg : Measurable g) :
    (∫ w, g (w 0) ∂Measure.infinitePi (fun _ : ℕ => μ)) = ∫ y, g y ∂μ := by
  have mp : MeasurePreserving (fun w : ℕ → Y => w 0) (Measure.infinitePi (fun _ : ℕ => μ)) μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0
  rw [← integral_map (φ := fun w : ℕ → Y => w 0) (f := g) mp.measurable.aemeasurable
    mg.aestronglyMeasurable, mp.map_eq]

private theorem root_on_tape {μ : Measure Y} [IsProbabilityMeasure μ] {r : Y → ℝ} {q k : ℝ}
    (mr : Measurable r) (h : MomentRoot μ r q k) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    Integrable (fun w => (multiplier q r 0 w)^k) P ∧ (∫ w, (multiplier q r 0 w)^k ∂P) = 1 ∧
    (∀ d : ℝ, 0 < d → ¬ (∀ᵐ w ∂P, 0 < multiplier q r 0 w →
      Real.log (multiplier q r 0 w) ∈ AddSubgroup.zmultiples d)) ∧
    Integrable (fun w => (multiplier q r 0 w)^k*Real.log (multiplier q r 0 w)) P ∧
    (∫ w, (multiplier q r 0 w)^k*Real.log (multiplier q r 0 w) ∂P) = tiltedMean μ r q k := by
  obtain ⟨hi, h1, hl, hn⟩ := h
  have mp : MeasurePreserving (fun w : ℕ → Y => w 0) (Measure.infinitePi (fun _ : ℕ => μ)) μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0
  have mA : Measurable (fun y => q*r y) := mr.const_mul q
  have mk : Measurable (fun y => (q*r y)^k) := mA.pow_const k
  refine ⟨mp.integrable_comp_of_integrable hi, (on_tape μ mk).trans h1, ?_,
    mp.integrable_comp_of_integrable hl, on_tape μ (mk.mul mA.log)⟩
  intro d hd hc
  apply hn d hd
  have mS : MeasurableSet {y | 0 < q*r y → Real.log (q*r y) ∈ AddSubgroup.zmultiples d} := by
    have hZ : MeasurableSet ((AddSubgroup.zmultiples d : AddSubgroup ℝ) : Set ℝ) :=
      (Set.countable_range (fun z : ℤ => z • d)).measurableSet
    exact (measurableSet_lt measurable_const mA).imp (mA.log hZ)
  have hc' := (ae_map_iff mp.measurable.aemeasurable mS).2 hc
  rwa [mp.map_eq] at hc'

omit [MeasurableSpace Y] in
private theorem perpetuity_eq (r : Y → ℝ) (q : ℝ) (w : ℕ → Y) :
    RareExcursionDetectorSpec.perpetuity r q w =
      ExcursionPerpetuityAtRoot.perpetuity (multiplier q r) w - 1 := rfl

private theorem testingError_eq (μ ν : Measure Y) [SFinite μ] [SFinite ν] (q a : ℝ) (n : ℕ)
    (b c : ℝ) : testingError μ ν q a n b c =
      value (Measure.pi (fun _ : Fin n => μ))
        (fun t : Icc b c => originalObservationLaw μ ν q a n t) := by
  unfold testingError
  rw [observationLaw_eq]
  rfl

private theorem observation_probability (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {q H : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (n : ℝ → ℕ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ h ∈ Icc 0 H, IsProbabilityMeasure (originalObservationLaw μ ν q a (n a) h) := by
  have hα : Tendsto (fun a : ℝ => H*a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0)).const_mul H
  filter_upwards [hα.eventually (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a h₁ h₂ h hh
  exact originalObservationLaw_probability μ ν (n a) hq hq1 (mul_nonneg hh.1 (le_of_lt h₂))
    ((mul_le_mul_of_nonneg_right hh.2 (le_of_lt h₂)).trans (le_of_lt h₁))

private theorem standardize (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q H x : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (n : ℝ → ℕ) (v : ℝ≥0) (hv : (v:ℝ) = x) (hx : 0 < x)
    (h : ∀ δ > 0, ∀ᶠ a in 𝓝[>] (0:ℝ), compare (originalObservationLaw μ ν q a (n a))
      (fun h => gaussianReal ((v:ℝ)*h) v) (Icc 0 H) δ) :
    ∀ δ > 0, ∀ᶠ a in 𝓝[>] (0:ℝ), withinLeCam (observationLaw μ ν q a (n a))
      (fun h => gaussianReal (h*Real.sqrt x) 1) (Icc 0 H) δ := by
  intro δ hδ
  have hv0 : 0 < v := by exact_mod_cast (hv ▸ hx : (0:ℝ) < v)
  filter_upwards [h δ hδ, observation_probability μ ν (H := H) hq hq1 n] with a ha hp
  rw [observationLaw_eq, withinLeCam_eq]
  have := compare_triangle _ _ _ _ hp (fun _ _ => inferInstance) (fun _ _ => inferInstance) ha
    (gaussian_standardization hv0 H)
  simpa only [add_zero, hv] using this
end bridge

private theorem regular_native_information {Y : Type u} [MeasurableSpace Y] (μ : Measure Y)
    (r : Y → ℝ) (q : ℝ) :
    regularInformation μ r q = (∫ w, (RareRawStationaryBlock.Z ((1-q)/q) 0
      (fun j => multiplier q r j w)-1)^2 ∂Measure.infinitePi (fun _ : ℕ => μ))*((1+q)/(1-q)) := by
  unfold regularInformation
  congr 2
  funext w
  simp only [RareRawStationaryBlock.Z, zero_add]
  rfl

theorem detection_regular : RegularStatement.{u} := by
  intro Y _ μ ν _ _ r q hr hne hq hq1 hI hM
  obtain ⟨y₀⟩ : Nonempty Y := nonempty_of_isProbabilityMeasure μ
  obtain ⟨ir, h1⟩ := ratio_facts hr
  obtain ⟨mr, r0, hν⟩ := hr
  have hq' : (1:ℝ)-q ≠ 0 := (sub_pos.mpr hq1).ne'
  have hBI := regular_native_information μ r q
  have key (τ : ℝ) : 2*(τ*((∫ w, (RareRawStationaryBlock.Z ((1-q)/q) 0
      (fun j => multiplier q r j w)-1)^2 ∂Measure.infinitePi (fun _ : ℕ => μ))*(q/(1-q)+1/2))) =
      τ*regularInformation μ r q := by
    rw [hBI]
    field_simp
    ring
  have hIpos : 0 < regularInformation μ r q := by
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let A := multiplier q r
    obtain ⟨mA, iA, nA, hd, hm, _⟩ := original_tape_input μ r mr r0 ir h1 hq hq1
    have mp : MeasurePreserving (fun w : ℕ → Y => w 0) P μ :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0
    have hac : ν ≪ μ := hν ▸ withDensity_absolutelyContinuous μ _
    have haer : ν.rnDeriv μ =ᵐ[μ] (fun y => ENNReal.ofReal (r y)) := by
      rw [← hν]
      exact Measure.rnDeriv_withDensity _ mr.ennreal_ofReal
    have eA : P.map (A 0) = μ.map (RarePhysicalMultiplier.multiplier 0 q μ ν) := by
      rw [show A 0 = (fun y => q*r y) ∘ (fun w : ℕ → Y => w 0) from rfl,
        ← Measure.map_map (mr.const_mul q) mp.measurable, mp.map_eq]
      apply Measure.map_congr
      filter_upwards [haer] with y hy
      rw [RarePhysicalMultiplier.multiplier, hy, ENNReal.toReal_ofReal (r0 y)]
      ring
    have hQ : (∫ w, A 0 w ∂P) = q := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (nA 0)), hm, ENNReal.toReal_ofReal hq.le]
      exact (mA 0).aestronglyMeasurable
    have h := RareGaussianCoefficientPositive.regular_actual_score_pos P A mA nA hd iA
      μ ν hac hne hq hq1 one_pos eA (mp.integrable_comp_of_integrable (ir.const_mul q))
      (mp.integrable_comp_of_integrable hI) hQ
      ((on_tape μ ((mr.const_mul q).pow_const 2)).trans_lt hM)
    rw [hBI]
    simpa only [one_mul, mul_comm] using h
  refine ⟨hIpos, ?_, ?_⟩
  · intro n τ hτ hT
    have hx : 0 < τ*regularInformation μ r q := mul_pos hτ hIpos
    refine ⟨fun H hH => ?_, fun b c hb hbc => ?_⟩
    · have h := original_regular_gaussian_anyH μ ν r mr ir r0 h1 hν y₀ n hq hq1 hH.le hI hM hτ.le hT
      dsimp only at h
      refine standardize μ ν hq.le hq1 n _ ?_ hx h
      exact key τ
    · have h := original_regular_gaussian_minimax μ ν r mr ir r0 h1 hν hne y₀ n hq hq1
        (hb.le.trans hbc) hb hbc le_rfl hI hM hτ hT
      dsimp only at h
      simp only [testingError_eq]
      rw [← key τ]
      exact h
  · intro n b c hb hbc
    have h := original_regular_gaussian_extreme_exposures μ ν r mr ir r0 h1 hν hne y₀ n hq hq1
      (hb.le.trans hbc) hb hbc le_rfl hI hM
    simp only [testingError_eq]
    exact h

theorem detection_critical : CriticalStatement.{u} := by
  intro Y _ μ ν _ _ r q hr hq hq1 hroot
  obtain ⟨y₀⟩ : Nonempty Y := nonempty_of_isProbabilityMeasure μ
  obtain ⟨ir, h1⟩ := ratio_facts hr
  obtain ⟨mr, r0, hν⟩ := hr
  obtain ⟨hkI, hk, hna, hm, hM⟩ := root_on_tape mr hroot
  have key (τ : ℝ) : 2*(τ*((((1-q)/q)^(2:ℝ)*(∫ w, ExcursionIncrement.inc 2
      (ExcursionPerpetuityAtRoot.perpetuity (multiplier q r) w-1)
      ∂Measure.infinitePi (fun _ : ℕ => μ))^2)/(2*∫ w, (multiplier q r 0 w)^(2:ℝ)*
        Real.log (multiplier q r 0 w) ∂Measure.infinitePi (fun _ : ℕ => μ)))) =
      τ*criticalInformation μ r q := by
    rw [hM, Real.rpow_two]
    change 2*(τ*(((1-q)/q)^2*(increment μ r q 2)^2/(2*tiltedMean μ r q 2))) =
      τ*(((1-q)/q)^2*(increment μ r q 2)^2/tiltedMean μ r q 2)
    rw [mul_comm (2:ℝ) (tiltedMean μ r q 2), ← div_div]
    ring
  have hIpos : 0 < criticalInformation μ r q := by
    obtain ⟨mA, iA, nA, hd, hma, _⟩ := original_tape_input μ r mr r0 ir h1 hq hq1
    have mp : MeasurePreserving (fun w : ℕ → Y => w 0) (Measure.infinitePi (fun _ : ℕ => μ)) μ :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0
    have hQ : (∫ w, multiplier q r 0 w ∂Measure.infinitePi (fun _ : ℕ => μ)) = q := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (nA 0)), hma,
        ENNReal.toReal_ofReal hq.le]
      exact (mA 0).aestronglyMeasurable
    have h := RareGaussianCoefficientPositive.critical_actual_pos _ _ mA nA hd iA hq hq1
      one_pos hQ hkI hk hm
    have h' := key 1
    rw [one_mul (criticalInformation μ r q)] at h'
    exact h' ▸ h
  refine ⟨hIpos, ?_, ?_⟩
  · intro n τ hτ hT
    have hx : 0 < τ*criticalInformation μ r q := mul_pos hτ hIpos
    refine ⟨fun H hH => ?_, fun b c hb hbc => ?_⟩
    · have h := original_critical_gaussian_anyH μ ν r mr ir r0 h1 hν y₀ n hq hq1 hH.le hkI hk hna hm
        hτ.le hT
      dsimp only at h
      refine standardize μ ν hq.le hq1 n _ ?_ hx h
      exact key τ
    · have h := original_critical_gaussian_minimax μ ν r mr ir r0 h1 hν y₀ n hq hq1
        (hb.le.trans hbc) hb hbc le_rfl hkI hk hna hm hτ hT
      dsimp only at h
      simp only [testingError_eq]
      rw [← key τ]
      exact h
  · intro n b c hb hbc
    have h := original_critical_gaussian_extreme_exposures μ ν r mr ir r0 h1 hν y₀ n hq hq1
      (hb.le.trans hbc) hb hbc le_rfl hkI hk hna hm
    simp only [testingError_eq]
    exact h

private theorem min_integral_unique {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {g g' : Ω → ℝ} (hf : ∀ k, Integrable (f k) P)
    (hg : Integrable g P) (hg' : Integrable g' P)
    (h : Tendsto (fun k => ∫ w, |f k w-g w| ∂P) atTop (𝓝 0))
    (h' : Tendsto (fun k => ∫ w, |f k w-g' w| ∂P) atTop (𝓝 0)) :
    (∫ w, min 1 (g w) ∂P) = ∫ w, min 1 (g' w) ∂P := by
  have hz : (∫ w, |g w-g' w| ∂P) ≤ 0 := by
    refine ge_of_tendsto' (by simpa only [add_zero] using h.add h') fun k => ?_
    have i₁ : Integrable (fun w => |f k w-g w|) P := ((hf k).sub hg).abs
    have i₂ : Integrable (fun w => |f k w-g' w|) P := ((hf k).sub hg').abs
    rw [← integral_add i₁ i₂]
    refine integral_mono (hg.sub hg').abs (i₁.add i₂) fun w => ?_
    change |g w-g' w| ≤ |f k w-g w|+|f k w-g' w|
    calc |g w-g' w| = |(f k w-g' w)-(f k w-g w)| := by congr 1; ring
      _ ≤ |f k w-g' w|+|f k w-g w| := abs_sub _ _
      _ = _ := add_comm _ _
  have he : (fun w => |g w-g' w|) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (hg.sub hg').abs).1
      (le_antisymm hz (integral_nonneg fun _ => abs_nonneg _))
  apply integral_congr_ae
  filter_upwards [he] with w hw
  rw [sub_eq_zero.mp (abs_eq_zero.mp hw)]

open RareCutoffCompound in
private theorem shell_mass {w : ℕ → CountMarks ℝ}
    (hw : ∀ i, ∀ j : Fin (w i).1, (w i).2 j ∈ shellRegion i) :
    shellPointProcess w (Iic 0) = 0 ∧ ∀ j : ℕ, shellPointProcess w (Ioi (delta j)) < ∞ := by
  have pos : ∀ i, ∀ x ∈ shellRegion i, 0 < x := by
    intro i x hx
    cases i with
    | zero => exact (delta_pos 0).trans hx
    | succ i => exact (delta_pos (i+1)).trans hx.1
  have anti : ∀ {i k : ℕ}, i ≤ k → delta k ≤ delta i := fun {i k} h => by
    unfold delta
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  constructor
  · rw [shellPointProcess_apply _ measurableSet_Iic]
    refine tsum_eq_zero_iff.2 fun i => ?_
    rw [pointMeasure_apply _ measurableSet_Iic]
    exact Finset.sum_eq_zero fun j _ =>
      indicator_of_notMem (fun h => absurd (pos i _ (hw i j)) (not_lt.2 h)) _
  · intro k
    rw [shellPointProcess_apply _ measurableSet_Ioi, tsum_eq_sum (s := Finset.range (k+1))]
    · refine ENNReal.sum_lt_top.2 fun i _ => ?_
      rw [pointMeasure_apply _ measurableSet_Ioi]
      refine ENNReal.sum_lt_top.2 fun j _ => ?_
      exact (indicator_le_self' (fun _ _ => zero_le_one) _).trans_lt ENNReal.one_lt_top
    · intro i hi
      rw [pointMeasure_apply _ measurableSet_Ioi]
      refine Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun h => ?_) _
      have hki : k+1 ≤ i := by simpa using hi
      obtain ⟨l, rfl⟩ : ∃ l, i = l+1 := ⟨i-1, by omega⟩
      exact absurd ((hw (l+1) j).2.trans (anti (by omega : k ≤ l))) (not_le.2 h)

open RareCutoffCompound in
private theorem process_mass {k R : ℝ} (hk : 0 < k) (hR : 0 < R) (f : Measure ℝ → ℝ) :
    ∀ᵐ m ∂RareGridComparison.reweight ((fullTape k R).map shellPointProcess) f,
      m (Iic 0) = 0 ∧ ∀ s > 0, m (Ioi s) < ∞ := by
  have hm : MeasurableSet {m : Measure ℝ | m (Iic 0) = 0 ∧ ∀ j : ℕ, m (Ioi (delta j)) < ∞} := by
    rw [ofPred_and, ofPred_forall]
    exact ((Measure.measurable_coe measurableSet_Iic) (measurableSet_singleton 0)).inter
      (MeasurableSet.iInter fun j => (Measure.measurable_coe measurableSet_Ioi) measurableSet_Iio)
  have h : ∀ᵐ m ∂(fullTape k R).map shellPointProcess,
      m (Iic 0) = 0 ∧ ∀ j : ℕ, m (Ioi (delta j)) < ∞ :=
    (ae_map_iff measurable_shellPointProcess.aemeasurable hm).2
      ((fullTape_support hk hR).mono fun _ hw => shell_mass hw)
  refine (withDensity_absolutelyContinuous _ _).ae_le (h.mono fun m hm => ⟨hm.1, fun s hs => ?_⟩)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hs
  exact (measure_mono (Ioi_subset_Ioi hj.le)).trans_lt (hm.2 j)

open RareCutoffCompound in
private theorem tilted_intensity_mass {k R h : ℝ} (hk : 1 < k) (hR : 0 < R)
    (hh : 0 ≤ h) :
    let Λ := (powerIntensity k R).withDensity (fun x => ENNReal.ofReal (1+h*x))
    Λ (Iic 0) = 0 ∧ ∀ s > 0, Λ (Ioi s) < ∞ := by
  change ((RarePoissonIntensity.intensity k R).withDensity
    (fun x => ENNReal.ofReal (1+h*x))) (Iic 0) = 0 ∧
      ∀ s > 0, ((RarePoissonIntensity.intensity k R).withDensity
        (fun x => ENNReal.ofReal (1+h*x))) (Ioi s) < ∞
  constructor
  · exact (withDensity_absolutelyContinuous _ _)
      (RarePoissonIntensity.intensity_no_nonpositive k R)
  · intro s hs
    have := levyCut_finite (zero_lt_one.trans hk) hR.le hs
    have hInt : Integrable (fun x : ℝ => 1+h*x) (levyCut k R s) :=
      (integrable_const (1:ℝ)).add ((cutoff_linear_integrable (R := R) hk hs).const_mul h)
    have hNonneg : 0 ≤ᵐ[levyCut k R s] fun x : ℝ => 1+h*x := by
      filter_upwards [ae_restrict_mem (μ := RarePoissonIntensity.intensity k R)
        measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hs.trans hx
      positivity
    rw [withDensity_apply _ measurableSet_Ioi]
    change (∫⁻ x, ENNReal.ofReal (1+h*x) ∂levyCut k R s) < ∞
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hNonneg]
    exact ENNReal.ofReal_lt_top

theorem detection_heavy : HeavyStatement.{u} := by
  intro Y _ μ ν _ _ r q k hr hq hq1 hk1 hk2 hroot
  obtain ⟨y₀⟩ : Nonempty Y := nonempty_of_isProbabilityMeasure μ
  obtain ⟨ir, h1⟩ := ratio_facts hr
  obtain ⟨mr, r0, hν⟩ := hr
  obtain ⟨hkI, hk, hna, hm, hM⟩ := root_on_tape mr hroot
  refine ⟨fun n τ H hτ hH hT => ?_, fun n b c hb hbc => ?_⟩
  · have hexp := original_heavy_poisson_experiment μ ν r mr ir r0 h1 hν y₀ n hq hq1 hH hk1 hk2 hτ
      hkI hk hna hm hT
    have hrisk := fun (b c : ℝ) (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ H) =>
      original_heavy_shell_bracket_risk_limit μ ν r mr ir r0 h1 hν y₀ n hq hq1 hH hk1 hk2 hτ
        hkI hk hna hm hb hbc hc hT
    dsimp only at hexp hrisk
    rw [hM] at hexp hrisk
    let R := τ*(((1-q)/q)^k*(increment μ r q k)^2/tiltedMean μ r q k)
    have hRpos : 0 < R := by
      let P := Measure.infinitePi (fun _ : ℕ => μ)
      obtain ⟨mA, iA, nA, hd, hma, _⟩ := original_tape_input μ r mr r0 ir h1 hq hq1
      have hne : ¬ multiplier q r 0 =ᵐ[P] fun _ => (1:ℝ) := fun e =>
        hna 1 one_pos (e.mono fun w hw _ => by
          rw [hw, Real.log_one]; exact (AddSubgroup.zmultiples (1:ℝ)).zero_mem)
      have hk0 : 0 < k := zero_lt_one.trans hk1
      have hΔ : 0 < increment μ r q k := (ExcursionHeadlineConstants.delta_positive P _ mA nA iA hd
        hne hk0 hkI hk).2
      have hμ := (ExcursionHeadlineConstants.actual_tilted_mean P _ (mA 0) (nA 0) hne hk0 hkI hk).1 hm
      rw [hM] at hμ
      exact mul_pos hτ (div_pos (mul_pos (Real.rpow_pos_of_pos
        (div_pos (sub_pos.mpr hq1) hq) _) (sq_pos_of_pos hΔ)) hμ)
    have hTape : IsProbabilityMeasure (RareCutoffCompound.fullTape k R) :=
      RareCutoffCompound.fullTape_probability (zero_lt_one.trans hk1) hRpos
    obtain ⟨L, mL, L0, hL, hLap, hcmp⟩ := hexp
    let Q : ℝ → Measure (Measure ℝ) := fun h => RareGridComparison.reweight
      ((RareCutoffCompound.fullTape k R).map RareCutoffCompound.shellPointProcess) (L h)
    have hobs := observation_probability μ ν (H := H) hq.le hq1 n
    refine ⟨Q, fun h hh => ⟨hL h hh, process_mass (zero_lt_one.trans hk1) hRpos (L h),
      (tilted_intensity_mass hk1 hRpos hh.1).1,
      (tilted_intensity_mass hk1 hRpos hh.1).2,
      fun f mf f0 _ s hs hfs => ?_⟩, fun δ hδ => ?_, ?_⟩
    · obtain ⟨j, hj⟩ := exists_nat_one_div_lt hs
      exact hLap h hh f mf f0 j fun x hx => hfs x (hx.trans hj.le)
    · filter_upwards [hcmp δ hδ] with a ha
      rw [observationLaw_eq, withinLeCam_eq]
      exact ha
    · intro b c hb hbc hc
      have h00 : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl, hH.le⟩
      have hbH : b ≤ H := hbc.trans hc
      have lim (d : ℝ) (hbd : b ≤ d) (hd : d ≤ H) :
          Tendsto (fun a => value (originalObservationLaw μ ν q a (n a) 0)
            (fun t : Icc b d => originalObservationLaw μ ν q a (n a) t)) (𝓝[>] (0:ℝ))
            (𝓝 (value (Q 0) (fun t : Icc b d => Q t))) :=
        compare_risk_limit (fun a => originalObservationLaw μ ν q a (n a)) Q (Icc 0 H) (Icc b d)
          (fun _ ht => ⟨hb.le.trans ht.1, ht.2.trans hd⟩) ⟨b, le_rfl, hbd⟩ 0 h00 hobs hL hcmp
      obtain ⟨g, _, ig, _, lg, tg⟩ := hrisk b c hb hbc hc
      obtain ⟨g', _, ig', _, lg', tg'⟩ := hrisk b b hb le_rfl hbH
      have hbm : b ∈ Icc 0 H := ⟨hb.le, hbH⟩
      have hsame := min_integral_unique (P := RareCutoffCompound.fullTape k R)
        (fun j => RareCutoffCompound.physical_cutoff_likelihood_integrable hk1 hk2 hRpos hb.le j)
        (ig b hbm) (ig' b hbm) (lg b hbm) (lg' b hbm)
      have e₁ := tendsto_nhds_unique (lim c hbc hc) tg
      have e₂ := tendsto_nhds_unique (lim b le_rfl hbH) tg'
      have e₃ : value (Q 0) (fun t : Icc b b => Q t) = value (Q 0) (fun _ : Unit => Q b) := by
        have : ∀ f : Measure ℝ → ℝ, worst (Q 0) (fun t : Icc b b => Q t) f =
            worst (Q 0) (fun _ : Unit => Q b) f := by
          intro f
          unfold worst
          congr 1
          ext x
          constructor
          · rintro ⟨t, rfl⟩
            exact ⟨(), congrArg (fun x => risk (Q 0) (Q x) f) (le_antisymm t.2.1 t.2.2)⟩
          · rintro ⟨_, rfl⟩
            exact ⟨⟨b, le_rfl, le_rfl⟩, rfl⟩
        unfold value
        simp only [this]
      have h := lim c hbc hc
      rw [e₁.trans (hsame.trans (e₂.symm.trans e₃))] at h
      simp only [testingError_eq]
      simpa only [null_originalObservation μ ν hq1, minimaxError_eq] using h
  · have h := original_heavy_extreme_risk μ ν r mr ir r0 h1 hν y₀ n hq hq1
      (hb.trans_le hbc) hk1 hk2 hkI hk hna hm hb hbc le_rfl
    simp only [testingError_eq]
    exact h

theorem poisson_law_unique : PoissonLawUnique := RareExcursionDetectorSpec.poissonLaw_unique

end RareExcursionDetectorPublished
