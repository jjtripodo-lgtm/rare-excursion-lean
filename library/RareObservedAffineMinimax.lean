module

public import RareFiniteMinimaxValue

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace RareObservedAffineMinimax
open RareRandomizedRiskTransfer RareFiniteMinimax

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def obsTilt (μ : Measure Ω) (z : Ω → ℝ) (h : ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (weight h (z x)))

theorem weight_measurable (h : ℝ) : Measurable (weight h) :=
  measurable_const.max (measurable_const.add (measurable_const.mul measurable_id))

theorem map_obsTilt (μ : Measure Ω) (z : Ω → ℝ) (mz : Measurable z) (h : ℝ) :
    (obsTilt μ z h).map z = tilt (μ.map z) h := by
  ext s hs
  have mh : Measurable (fun x : ℝ => ENNReal.ofReal (1+h*x)) :=
    (measurable_const.add (measurable_const.mul measurable_id)).ennreal_ofReal
  rw [Measure.map_apply mz hs,obsTilt,tilt,
    withDensity_apply _ (mz hs), withDensity_apply _ hs, Measure.restrict_map mz hs,
    lintegral_map mh mz]
  congr 1
  funext x
  simp [weight, ENNReal.ofReal_max]

theorem score_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z : Ω → ℝ) (mz : Measurable z) : IsProbabilityMeasure (μ.map z) :=
  ⟨by simp [Measure.map_apply mz MeasurableSet.univ]⟩

theorem obsTilt_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z : Ω → ℝ) (mz : Measurable z) (iz : Integrable z μ) (hz : ∫ x, z x ∂μ = 0)
    (h : ℝ) (hp : ∀ᵐ x ∂μ, 0 ≤ 1+h*z x) : IsProbabilityMeasure (obsTilt μ z h) := by
  let := score_probability μ z mz
  have hi := (integrable_map_measure measurable_id.aestronglyMeasurable mz.aemeasurable).2 iz
  have he : (∫ x : ℝ, x ∂(μ.map z)) = 0 := by
    change (∫ x : ℝ, id x ∂(μ.map z)) = 0
    rw [integral_map mz.aemeasurable measurable_id.aestronglyMeasurable]
    exact hz
  have hp' : ∀ᵐ x ∂(μ.map z), 0 ≤ 1+h*x :=
    (ae_map_iff mz.aemeasurable (measurableSet_le measurable_const
      (measurable_const.add (measurable_const.mul measurable_id)))).2 hp
  let := tilt_probability (μ.map z) hi he h hp'
  constructor
  have hh : ((obsTilt μ z h).map z) Set.univ = 1 := by
    rw [map_obsTilt μ z mz h, measure_univ]
  simpa only [Measure.map_apply mz MeasurableSet.univ,Set.preimage_univ] using hh

theorem obs_product_density (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z : Ω → ℝ) (mz : Measurable z) (iz : Integrable z μ) (hz : ∫ x, z x ∂μ = 0)
    (h : ℝ) (hp : ∀ᵐ x ∂μ, 0 ≤ 1+h*z x) (n : ℕ) :
    Measure.pi (fun _ : Fin n => obsTilt μ z h) =
      (Measure.pi (fun _ : Fin n => μ)).withDensity
        (fun x => ENNReal.ofReal (likelihood h (fun i => z (x i)))) := by
  let := obsTilt_probability μ z mz iz hz h hp
  let := score_probability μ z mz
  let f := weight h ∘ z
  have hf : Integrable f μ := (integrable_map_measure
    (weight_measurable h).aestronglyMeasurable mz.aemeasurable).1
    (weight_integrable (μ.map z)
      ((integrable_map_measure measurable_id.aestronglyMeasurable mz.aemeasurable).2 iz) h)
  apply Measure.pi_eq
  intro s ms
  rw [withDensity_apply _ (MeasurableSet.univ_pi ms), Measure.restrict_pi_pi]
  have hw (i : Fin n) : Integrable f (μ.restrict (s i)) := hf.restrict
  change (∫⁻ x, ENNReal.ofReal (∏ i, f (x i)) ∂Measure.pi (fun i => μ.restrict (s i))) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hw)
    (.of_forall (fun x => Finset.prod_nonneg fun i _ => le_max_left _ _)),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    rw [ofReal_integral_eq_lintegral_ofReal (hw i) (.of_forall fun _ => le_max_left _ _)]
    exact (withDensity_apply _ (ms i)).symm
  · exact fun i _ => integral_nonneg (fun _ => le_max_left _ _)

theorem score_word_map (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Ω → ℝ)
    (mz : Measurable z) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => μ)).map (fun x i => z (x i)) =
      Measure.pi (fun _ : Fin n => μ.map z) := by
  let := score_probability μ z mz
  exact Measure.pi_map_pi (fun _ => mz.aemeasurable)


theorem obs_affine_product_value {Θ : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z : Ω → ℝ) (mz : Measurable z) (iz : Integrable z μ) (hz : (∫ x, z x ∂μ) = 0)
    (n : ℕ) (b : Θ → ℝ) (t₀ : Θ) (hb0 : 0 ≤ b t₀) (hbmin : ∀ t, b t₀ ≤ b t)
    (hb : ∀ t, ∀ᵐ x ∂μ, 0 ≤ 1+b t*z x) :
    value (Measure.pi (fun _ : Fin n => μ))
        (fun t => Measure.pi (fun _ : Fin n => obsTilt μ z (b t))) =
      ∫ x, min 1 (likelihood (b t₀) (fun i => z (x i))) ∂Measure.pi (fun _ : Fin n => μ) := by
  let s : (Fin n → Ω) → (Fin n → ℝ) := fun x i => z (x i)
  have ms : Measurable s := Measurable.of_eval fun i => mz.comp (measurable_pi_apply i)
  let Q := Measure.pi (fun _ : Fin n => μ)
  let P := fun t => Measure.pi (fun _ : Fin n => obsTilt μ z (b t))
  let q := μ.map z
  let a := b t₀
  let L : (Fin n → Ω) → ℝ := likelihood a ∘ s
  let R := ∫ x, min 1 (L x) ∂Q
  let : ∀ t, IsProbabilityMeasure (obsTilt μ z (b t)) :=
    fun t => obsTilt_probability μ z mz iz hz (b t) (hb t)
  let : ∀ t, IsProbabilityMeasure (P t) := fun _ => inferInstance
  let : IsProbabilityMeasure q := score_probability μ z mz
  have iq := (integrable_map_measure measurable_id.aestronglyMeasurable mz.aemeasurable).2 iz
  have hq : (∫ y : ℝ, y ∂q) = 0 := by
    change (∫ y : ℝ, id y ∂q) = 0
    rw [integral_map mz.aemeasurable measurable_id.aestronglyMeasurable]
    exact hz
  have hb' (t : Θ) : ∀ᵐ y ∂q, 0 ≤ 1+b t*y :=
    (ae_map_iff mz.aemeasurable (measurableSet_le measurable_const
      (measurable_const.add (measurable_const.mul measurable_id)))).2 (hb t)
  have hQ : Q.map s = Measure.pi (fun _ : Fin n => q) := score_word_map μ z mz n
  have hP (t : Θ) : (P t).map s = Measure.pi (fun _ : Fin n => tilt q (b t)) := by
    have hh := score_word_map (obsTilt μ z (b t)) z mz n
    simpa only [P,s,map_obsTilt μ z mz] using hh
  have mL : Measurable L := (likelihood_measurable a).comp ms
  have iL : Integrable L Q :=
    (integrable_map_measure (likelihood_measurable a).aestronglyMeasurable ms.aemeasurable).1
      (hQ.symm ▸ Integrable.fintype_prod (fun _ => weight_integrable q iq a))
  have nL (x : Fin n → Ω) : 0 ≤ L x := likelihood_nonnegative a (s x)
  have hre : R = ∫ x, min 1 (likelihood a x) ∂Measure.pi (fun _ : Fin n => q) := by
    have mm : Measurable (fun x : Fin n → ℝ => min 1 (likelihood a x)) :=
      measurable_const.min (likelihood_measurable a)
    change (∫ x, (fun y => min 1 (likelihood a y)) (s x) ∂Q) = _
    rw [← integral_map ms.aemeasurable mm.aestronglyMeasurable,hQ]
  change value Q P = R
  have ht := exact_finite_minimax q iq hq n hb0 (hb' t₀)
  let f₀ : (Fin n → Ω) → ℝ := rejection a ∘ s
  have tf₀ : Test f₀ := ⟨ht.2.1.comp ms, fun x => ht.2.2.1 (s x)⟩
  refine RareFiniteMinimaxValue.value_eq_of_attainment Q P t₀ R ?_ f₀ tf₀ ?_
  · intro f hf
    have hL' : Integrable (fun x => L x*(1-f x)) Q := iL.mono'
      (mL.mul ((compl_test hf).1)).aestronglyMeasurable
      (.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (nL x) ((compl_test hf).2 x).1)]
        exact mul_le_of_le_one_right (nL x) ((compl_test hf).2 x).2)
    have hden : P t₀ = Q.withDensity (fun x => ENNReal.ofReal (L x)) :=
      obs_product_density μ z mz iz hz a (hb t₀) n
    have hInt : (∫ x, 1-f x ∂P t₀) = ∫ x, L x*(1-f x) ∂Q := by
      rw [hden,integral_withDensity_eq_integral_toReal_smul mL.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp_rw [ENNReal.toReal_ofReal (nL _),smul_eq_mul]
    unfold RareRandomizedRiskTransfer.risk
    rw [hInt,← integral_add (test_integrable hf) hL']
    exact likelihood_threshold Q L f iL mL nL hf.1 hf.2
  · intro t
    have hr : RareRandomizedRiskTransfer.risk Q (P t) f₀ = RareFiniteMinimax.risk q n (b t) (@rejection n a) := by
      unfold RareRandomizedRiskTransfer.risk RareFiniteMinimax.risk
      change (∫ x, rejection a (s x) ∂Q) + (∫ x, 1-rejection a (s x) ∂P t) = _
      have mc : Measurable (fun x : Fin n → ℝ => 1-rejection a x) :=
        measurable_const.sub ht.2.1
      change _ + (∫ x, (fun y => 1-rejection a y) (s x) ∂P t) = _
      rw [← integral_map ms.aemeasurable ht.2.1.aestronglyMeasurable,hQ,
        ← integral_map ms.aemeasurable mc.aestronglyMeasurable,hP t]
    rw [hr,hre]
    exact ht.2.2.2.2 (b t) (hbmin t) (hb' t)

end RareObservedAffineMinimax
