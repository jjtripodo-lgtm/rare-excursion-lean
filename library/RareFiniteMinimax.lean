module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace RareFiniteMinimax

theorem scalar_affine_order (μ : Measure ℝ) (f : ℝ → ℝ) (hf : Monotone f)
    (hi : Integrable (fun z : ℝ => z) μ) (hz : (∫ z, z ∂μ) = 0)
    (hif : Integrable f μ) (hizf : Integrable (fun z => z * f z) μ)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ z, (1+a*z)*f z ∂μ) ≤ ∫ z, (1+b*z)*f z ∂μ := by
  have hmain : 0 ≤ ∫ z, z * f z ∂μ := by
    have hx : (∫ z, z * (f z-f 0) ∂μ) = ∫ z, z*f z ∂μ := by
      simp_rw [mul_sub, mul_comm _ (f 0)]
      rw [integral_sub hizf (hi.const_mul _),integral_const_mul,hz,mul_zero,sub_zero]
    rw [← hx]
    apply integral_nonneg
    intro z
    rcases le_total 0 z with h|h
    · exact mul_nonneg h (sub_nonneg.mpr (hf h))
    · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (hf h))
  have he (h : ℝ) : (∫ z, (1+h*z)*f z ∂μ) =
      (∫ z, f z ∂μ) + h * ∫ z, z*f z ∂μ := by
    simp_rw [add_mul,one_mul,mul_assoc]
    rw [integral_add hif (hizf.const_mul h),integral_const_mul]
  rw [he,he]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hab hmain) _

/-- The likelihood threshold minimizes the sum of type I and type II error.
This statement includes randomized tests. -/
theorem likelihood_threshold {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (L f : Ω → ℝ) (hL : Integrable L μ) (mL : Measurable L)
    (hLn : ∀ x, 0 ≤ L x) (hf : Measurable f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (∫ x, min 1 (L x) ∂μ) ≤ ∫ x, f x + L x*(1-f x) ∂μ := by
  have i0 : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hf01 x).1]; exact (hf01 x).2)
  have i1 : Integrable (fun x => L x*(1-f x)) μ := hL.mono'
    ((hL.aestronglyMeasurable).mul ((measurable_const.sub hf).aestronglyMeasurable))
    (.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hLn x) (sub_nonneg.mpr (hf01 x).2))]
      exact mul_le_of_le_one_right (hLn x) (by linarith [(hf01 x).1]))
  have im : Integrable (fun x => min 1 (L x)) μ :=
    (integrable_const (1:ℝ)).mono' ((measurable_const.min mL).aestronglyMeasurable)
      (.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (hLn x))]
        exact min_le_left _ _)
  apply integral_mono im (i0.add i1)
  intro x
  change min 1 (L x) ≤ f x + L x * (1-f x)
  rcases le_total 1 (L x) with h|h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hf01 x).2)]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (hf01 x).1]

theorem likelihood_threshold_attains {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L : Ω → ℝ) :
    (∫ x, min 1 (L x) ∂μ) =
      ∫ x, (if 1 ≤ L x then (1:ℝ) else 0) +
        L x*(1-(if 1 ≤ L x then (1:ℝ) else 0)) ∂μ := by
  apply integral_congr_ae
  filter_upwards [] with x
  split_ifs with h
  · simp [min_eq_left h]
  · simp [min_eq_right (le_of_not_ge h)]


def expectLE (μ ν : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Measurable f → Monotone f → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
    (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν

private theorem bounded_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : Ω → ℝ) (mf : Measurable f)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : Integrable f μ :=
  Integrable.of_bound mf.aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hf x).1]
    exact (hf x).2)

noncomputable def tilt (μ : Measure ℝ) (h : ℝ) :=
  μ.withDensity (fun z => ENNReal.ofReal (1+h*z))

theorem tilt_integral (μ : Measure ℝ) (h : ℝ) (f : ℝ → ℝ)
    (hp : ∀ᵐ z ∂μ, 0 ≤ 1+h*z) :
    (∫ z, f z ∂tilt μ h) = ∫ z, (1+h*z)*f z ∂μ := by
  unfold tilt
  have m : Measurable (fun z : ℝ => ENNReal.ofReal (1+h*z)) :=
    ((measurable_const.add (measurable_const.mul measurable_id)).ennreal_ofReal)
  rw [integral_withDensity_eq_integral_toReal_smul m
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hp] with z hz
  rw [ENNReal.toReal_ofReal hz,smul_eq_mul]

theorem tilt_order (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (fun z : ℝ => z) μ) (hz : (∫ z, z ∂μ) = 0)
    {a b : ℝ} (hab : a ≤ b) (ha : ∀ᵐ z ∂μ, 0 ≤ 1+a*z) (hb : ∀ᵐ z ∂μ, 0 ≤ 1+b*z) :
    expectLE (tilt μ a) (tilt μ b) := by
  intro f mf hm hf
  rw [tilt_integral μ a f ha, tilt_integral μ b f hb]
  apply scalar_affine_order μ f hm hi hz (bounded_integrable μ f mf hf) _ hab
  apply hi.abs.mono' (measurable_id.mul mf).aestronglyMeasurable
  filter_upwards [] with x
  change ‖x * f x‖ ≤ |x|
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf x).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf x).2

theorem tilt_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (fun z : ℝ => z) μ) (hz : (∫ z, z ∂μ) = 0)
    (h : ℝ) (hp : ∀ᵐ z ∂μ, 0 ≤ 1+h*z) : IsProbabilityMeasure (tilt μ h) := by
  constructor
  unfold tilt
  have hw : Integrable (fun z => 1+h*z) μ := (integrable_const (1:ℝ)).add (hi.const_mul h)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw hp,
    integral_add (integrable_const (1:ℝ)) (hi.const_mul h),integral_const_mul,hz]
  simp

private theorem head_product_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {n : ℕ}
    (f : (Fin (n+1) → ℝ) → ℝ) (mf : Measurable f) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂Measure.pi (Fin.cons μ (fun _ : Fin n => ν))) =
      ∫ y, ∫ x, f (Fin.cons x y) ∂μ ∂Measure.pi (fun _ : Fin n => ν) := by
  let Q : Fin (n+1) → Measure ℝ := Fin.cons μ (fun _ : Fin n => ν)
  have hP (i : Fin (n+1)) : IsProbabilityMeasure (Q i) := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simpa [Q]
  let : ∀ i, IsProbabilityMeasure (Q i) := hP
  have h := (measurePreserving_piFinSuccAbove Q 0).symm
  rw [← h.integral_comp']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.zero_succAbove, Q, Fin.cons_zero,Fin.cons_succ,Equiv.coe_fn_mk,Fin.insertNth_zero]
  have mf' : Measurable (fun p : ℝ × (Fin n → ℝ) => f (Fin.cons p.1 p.2)) := by
    apply mf.comp (Measurable.of_eval _)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using measurable_fst (β := Fin n → ℝ)
    · simpa [Function.comp_def] using (measurable_pi_apply j).comp (measurable_snd (α := ℝ))
  exact integral_prod_symm _ (bounded_integrable _ _ mf' (fun p => hf _))

theorem product_order {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : expectLE μ ν) (n : ℕ)
    (f : (Fin n → ℝ) → ℝ) (mf : Measurable f) (hm : Monotone f)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂Measure.pi (fun _ => μ)) ≤ ∫ x, f x ∂Measure.pi (fun _ => ν) := by
  induction n with
  | zero =>
    let z : Fin 0 → ℝ := fun i => i.elim0
    have he : f = fun _ => f z := funext (fun x => congrArg f (Subsingleton.elim x z))
    rw [he]
    simp
  | succ n ih =>
    have hcons (m : Measure ℝ) : (fun _ : Fin (n+1) => m) =
        Fin.cons m (fun _ => m) := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [hcons μ,hcons ν,head_product_integral μ μ f mf hf,head_product_integral ν ν f mf hf]
    let g (m : Measure ℝ) (y : Fin n → ℝ) := ∫ x, f (Fin.cons x y) ∂m
    have mg (m : Measure ℝ) [IsProbabilityMeasure m] : Measurable (g m) := by
      have hmc : Measurable (fun p : (Fin n → ℝ) × ℝ => f (Fin.cons p.2 p.1)) := by
        apply mf.comp (Measurable.of_eval _)
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using measurable_snd (α := Fin n → ℝ)
        · simpa [Function.comp_def] using (measurable_pi_apply j).comp (measurable_fst (β := ℝ))
      exact hmc.stronglyMeasurable.integral_prod_right'.measurable
    have mfy (y : Fin n → ℝ) : Measurable (fun x : ℝ => f (Fin.cons x y)) := by
      apply mf.comp (Measurable.of_eval _)
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]; exact measurable_id
      · simp
    have ycons (a : ℝ) {x y : Fin n → ℝ} (hxy : x ≤ y) :
        (Fin.cons a x : Fin (n+1) → ℝ) ≤ Fin.cons a y := by
      intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [hxy _]
    have xcons (y : Fin n → ℝ) {a b : ℝ} (hab : a ≤ b) :
        (Fin.cons a y : Fin (n+1) → ℝ) ≤ Fin.cons b y := by
      intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [hab]
    have bg (m : Measure ℝ) [IsProbabilityMeasure m] (y : Fin n → ℝ) :
        g m y ∈ Set.Icc (0:ℝ) 1 := by
      constructor
      · exact integral_nonneg (fun x => (hf _).1)
      · change (∫ x, f (Fin.cons x y) ∂m) ≤ 1
        rw [show (1:ℝ) = ∫ _ : ℝ, (1:ℝ) ∂m by simp]
        exact integral_mono (bounded_integrable _ _ (mfy y) (fun _ => hf _))
          (integrable_const 1) (fun _ => (hf _).2)
    have gmon : Monotone (g μ) := by
      intro x y hxy
      exact integral_mono (bounded_integrable _ _ (mfy x) (fun _ => hf _))
        (bounded_integrable _ _ (mfy y) (fun _ => hf _)) (fun a => hm (ycons a hxy))
    calc
      (∫ y, g μ y ∂Measure.pi (fun _ : Fin n => μ)) ≤
          ∫ y, g μ y ∂Measure.pi (fun _ : Fin n => ν) := ih _ (mg μ) gmon (bg μ)
      _ ≤ ∫ y, g ν y ∂Measure.pi (fun _ : Fin n => ν) :=
        integral_mono (bounded_integrable _ _ (mg μ) (bg μ)) (bounded_integrable _ _ (mg ν) (bg ν))
          (fun y => h _ (mfy y) (fun _ _ hab => hm (xcons y hab)) (fun _ => hf _))


noncomputable def weight (h z : ℝ) := max 0 (1+h*z)

noncomputable def likelihood {n : ℕ} (h : ℝ) (x : Fin n → ℝ) :=
  ∏ i, weight h (x i)

theorem likelihood_measurable {n : ℕ} (h : ℝ) : Measurable (@likelihood n h) :=
  Finset.measurable_prod _ (fun i _ =>
    measurable_const.max (measurable_const.add (measurable_const.mul (measurable_pi_apply i))))

theorem likelihood_nonnegative {n : ℕ} (h : ℝ) (x : Fin n → ℝ) :
    0 ≤ likelihood h x := Finset.prod_nonneg (fun _ _ => le_max_left _ _)

theorem likelihood_monotone {n : ℕ} {h : ℝ} (hh : 0 ≤ h) :
    Monotone (@likelihood n h) := by
  intro x y hxy
  unfold likelihood
  apply Finset.prod_le_prod₀ (fun i _ => show 0 ≤ weight h (x i) from le_max_left _ _)
  intro i _
  exact max_le_max le_rfl (add_le_add_right (mul_le_mul_of_nonneg_left (hxy i) hh) 1)

theorem weight_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (fun z : ℝ => z) μ) (h : ℝ) :
    Integrable (weight h) μ := by
  have hh : Integrable (fun z => 1+h*z) μ := (integrable_const (1:ℝ)).add (hi.const_mul h)
  apply hh.abs.mono' (measurable_const.max (measurable_const.add
      (measurable_const.mul measurable_id))).aestronglyMeasurable
  filter_upwards [] with x
  change ‖weight h x‖ ≤ |1+h*x|
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) (le_abs_self _)

theorem product_density (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (fun z : ℝ => z) μ) (hz : (∫ z, z ∂μ) = 0)
    (h : ℝ) (hp : ∀ᵐ z ∂μ, 0 ≤ 1+h*z) (n : ℕ) :
    Measure.pi (fun _ : Fin n => tilt μ h) =
      (Measure.pi (fun _ : Fin n => μ)).withDensity (fun x => ENNReal.ofReal (likelihood h x)) := by
  let : IsProbabilityMeasure (tilt μ h) := tilt_probability μ hi hz h hp
  apply Measure.pi_eq
  intro s ms
  rw [withDensity_apply _ (MeasurableSet.univ_pi ms), Measure.restrict_pi_pi]
  have hw (i : Fin n) : Integrable (weight h) (μ.restrict (s i)) :=
    (weight_integrable μ hi h).restrict
  have hI : Integrable (likelihood h) (Measure.pi (fun i => μ.restrict (s i))) :=
    Integrable.fintype_prod hw
  rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall (likelihood_nonnegative h))]
  unfold likelihood
  rw [integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    rw [ofReal_integral_eq_lintegral_ofReal (hw i) (.of_forall fun _ => le_max_left _ _)]
    unfold tilt
    rw [withDensity_apply _ (ms i)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hp] with z hz
    simp [weight,max_eq_right hz]
  · exact fun i _ => integral_nonneg (fun _ => le_max_left _ _)

theorem product_expectation (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (fun z : ℝ => z) μ) (hz : (∫ z, z ∂μ) = 0)
    (h : ℝ) (hp : ∀ᵐ z ∂μ, 0 ≤ 1+h*z) (n : ℕ) (f : (Fin n → ℝ) → ℝ) :
    (∫ x, f x ∂Measure.pi (fun _ : Fin n => tilt μ h)) =
      ∫ x, likelihood h x * f x ∂Measure.pi (fun _ : Fin n => μ) := by
  rw [product_density μ hi hz h hp, integral_withDensity_eq_integral_toReal_smul
    ((likelihood_measurable h).ennreal_ofReal) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (likelihood_nonnegative h _),smul_eq_mul]


noncomputable def rejection {n : ℕ} (a : ℝ) (x : Fin n → ℝ) : ℝ :=
  if 1 ≤ likelihood a x then 1 else 0

noncomputable def risk (μ : Measure ℝ) (n : ℕ) (b : ℝ) (f : (Fin n → ℝ) → ℝ) :=
  (∫ x, f x ∂Measure.pi (fun _ : Fin n => μ)) +
    ∫ x, (1-f x) ∂Measure.pi (fun _ : Fin n => tilt μ b)

theorem risk_likelihood (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (fun z : ℝ => z) μ) (hz : (∫ z, z ∂μ) = 0)
    (b : ℝ) (hb : ∀ᵐ z ∂μ, 0 ≤ 1+b*z) (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (mf : Measurable f) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    risk μ n b f = ∫ x, f x + likelihood b x*(1-f x) ∂Measure.pi (fun _ : Fin n => μ) := by
  unfold risk
  rw [product_expectation μ hi hz b hb]
  have iL : Integrable (@likelihood n b) (Measure.pi (fun _ : Fin n => μ)) :=
    Integrable.fintype_prod (fun _ => weight_integrable μ hi b)
  have iL' : Integrable (fun x => likelihood b x * (1-f x)) (Measure.pi (fun _ : Fin n => μ)) :=
    iL.mono' ((likelihood_measurable b).mul (measurable_const.sub mf)).aestronglyMeasurable
      (.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg
          (mul_nonneg (likelihood_nonnegative b x) (sub_nonneg.mpr (hf x).2))]
        exact mul_le_of_le_one_right (likelihood_nonnegative b x) (by linarith [(hf x).1]))
  exact (integral_add (bounded_integrable _ _ mf hf) iL').symm

/-- The same likelihood-threshold test is minimax against EVERY parameter family
containing a and lying above a, as long as each affine tilt is a probability.
The two bound directions explicitly quantify over randomized tests. -/
theorem exact_finite_minimax (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (fun z : ℝ => z) μ) (hz : (∫ z, z ∂μ) = 0)
    (n : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ᵐ z ∂μ, 0 ≤ 1+a*z) :
    let R := ∫ x, min 1 (likelihood a x) ∂Measure.pi (fun _ : Fin n => μ)
    (∀ f : (Fin n → ℝ) → ℝ, Measurable f → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
      R ≤ risk μ n a f) ∧
    Measurable (@rejection n a) ∧
    (∀ x : Fin n → ℝ, rejection a x ∈ Set.Icc (0:ℝ) 1) ∧
    risk μ n a (@rejection n a) = R ∧
    (∀ b, a ≤ b → (∀ᵐ z ∂μ, 0 ≤ 1+b*z) → risk μ n b (@rejection n a) ≤ R) := by
  dsimp only
  have mr : Measurable (@rejection n a) :=
    Measurable.ite (measurableSet_le measurable_const (likelihood_measurable a))
      measurable_const measurable_const
  have br (x : Fin n → ℝ) : rejection a x ∈ Set.Icc (0:ℝ) 1 := by
    unfold rejection
    split <;> simp
  have hopt : risk μ n a (@rejection n a) =
      ∫ x, min 1 (likelihood a x) ∂Measure.pi (fun _ : Fin n => μ) := by
    rw [risk_likelihood μ hi hz a ha n _ mr br]
    exact (likelihood_threshold_attains _ (@likelihood n a)).symm
  refine ⟨?_,mr,br,hopt,?_⟩
  · intro f mf hf
    rw [risk_likelihood μ hi hz a ha n f mf hf]
    exact likelihood_threshold _ (@likelihood n a) f
      (Integrable.fintype_prod fun _ => weight_integrable μ hi a)
      (likelihood_measurable a) (likelihood_nonnegative a) mf hf
  · intro b hab hb
    rw [← hopt]
    let : IsProbabilityMeasure (tilt μ a) := tilt_probability μ hi hz a ha
    let : IsProbabilityMeasure (tilt μ b) := tilt_probability μ hi hz b hb
    have hm : Monotone (@rejection n a) := by
      intro x y hxy
      unfold rejection
      by_cases hx : 1 ≤ likelihood a x
      · have hy := hx.trans (likelihood_monotone ha0 hxy)
        simp [hx,hy]
      · split_ifs <;> norm_num
    have ho := product_order (tilt_order μ hi hz hab ha hb) n (@rejection n a) mr hm br
    unfold risk
    rw [integral_sub (integrable_const _) (bounded_integrable _ _ mr br),
      integral_sub (integrable_const _) (bounded_integrable _ _ mr br)]
    simp only [integral_const,probReal_univ,one_smul]
    linarith

end RareFiniteMinimax
