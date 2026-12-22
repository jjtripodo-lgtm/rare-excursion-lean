module

public import RareHellingerProduct
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareRawProductStrip
open RareHellingerProduct
noncomputable section

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]

def joint (u : ∀ i, E i → ℝ) (x : ∀ i, E i) : ℝ := ∏ i, u i (x i)

theorem joint_integrable (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (u : ∀ i, E i → ℝ) (hu : ∀ i, Integrable (u i) (μ i)) :
    Integrable (joint u) (Measure.pi μ) := Integrable.fintype_prod_dep hu

omit [∀ i, MeasurableSpace (E i)] in
theorem joint_nonneg (u : ∀ i, E i → ℝ) (hu : ∀ i x, 0 ≤ u i x) (x : ∀ i, E i) :
    0 ≤ joint u x := Finset.prod_nonneg (fun i _ => hu i (x i))

theorem joint_unit (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (u : ∀ i, E i → ℝ) (hu : ∀ i, (∫ x, u i x ∂μ i) = 1) :
    (∫ x, joint u x ∂Measure.pi μ) = 1 := by
  unfold joint
  rw [integral_fintype_prod_eq_prod]
  simp [hu]

theorem affinity_joint (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (u v : ∀ i, E i → ℝ) (hu : ∀ i x, 0 ≤ u i x) (hv : ∀ i x, 0 ≤ v i x) :
    affinity (Measure.pi μ) (joint u) (joint v) = ∏ i, affinity (μ i) (u i) (v i) := by
  unfold affinity
  rw [← integral_fintype_prod_eq_prod]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  unfold joint
  rw [Real.sqrt_prod Finset.univ (fun i _ => hu i (x i)), Real.sqrt_prod Finset.univ (fun i _ => hv i (x i)),
      Finset.prod_mul_distrib]

omit [Fintype ι] in
theorem one_sub_prod_le (s : Finset ι) (f : ι → ℝ) (hl : ∀ i, 0 ≤ f i)
    (hh : ∀ i, f i ≤ 1) :
    1 - (∏ i ∈ s, f i) ≤ ∑ i ∈ s, (1-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.prod_insert his, Finset.sum_insert his]
    have hn : 0 ≤ 1-∏ j ∈ s, f j := sub_nonneg.mpr
      (Finset.prod_le_one₀ (fun j _ => hl j) (fun j _ => hh j))
    nlinarith only [ih,mul_nonneg (sub_nonneg.mpr (hh i)) hn]

/-- Uniform product estimate for actual independently sampled (possibly unequal-length)
raw observation windows. No conditioning on accept/reject marks is used. -/
theorem joint_cost_le (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (u v : ∀ i, E i → ℝ)
    (iu : ∀ i, Integrable (u i) (μ i)) (iv : ∀ i, Integrable (v i) (μ i))
    (hu : ∀ i x, 0 ≤ u i x) (hv : ∀ i x, 0 ≤ v i x)
    (hU : ∀ i, (∫ x, u i x ∂μ i) = 1) (hV : ∀ i, (∫ x, v i x ∂μ i) = 1) :
    cost (Measure.pi μ) (joint u) (joint v) ≤ ∑ i, cost (μ i) (u i) (v i) := by
  have hj := (cost_affinity (Measure.pi μ) (joint u) (joint v)
    (joint_integrable μ u iu) (joint_integrable μ v iv) (joint_nonneg u hu) (joint_nonneg v hv)).2
  rw [joint_unit μ u hU,joint_unit μ v hV, affinity_joint μ u v hu hv] at hj
  let a := fun i => affinity (μ i) (u i) (v i)
  have ha0 (i) : 0 ≤ a i := integral_nonneg (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hi (i) : cost (μ i) (u i) (v i) = 2*(1-a i) := by
    have h := (cost_affinity (μ i) (u i) (v i) (iu i) (iv i) (hu i) (hv i)).2
    rw [hU,hV] at h
    dsimp [a]
    linarith
  have ha1 (i) : a i ≤ 1 := by linarith [cost_nonneg (μ i) (u i) (v i),hi i]
  simp_rw [hi]
  rw [← Finset.mul_sum]
  have h := one_sub_prod_le Finset.univ a ha0 ha1
  change 1 - (∏ i, affinity (μ i) (u i) (v i)) ≤ _ at h
  linarith

/-- The product of independent group laws equals the null product reweighted by
the product of the *unlabelled* group likelihood ratios. -/
theorem pi_withDensity_joint (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (u : ∀ i, E i → ℝ) (iu : ∀ i, Integrable (u i) (μ i))
    (hu : ∀ i x, 0 ≤ u i x) (hu₁ : ∀ i, (∫ x, u i x ∂μ i) = 1) :
    Measure.pi (fun i => (μ i).withDensity (fun x => ENNReal.ofReal (u i x))) =
      (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (joint u x)) := by
  have hwd (i : ι) : IsProbabilityMeasure
      ((μ i).withDensity (fun x => ENNReal.ofReal (u i x))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (iu i) (ae_of_all _ (hu i)),hu₁,ENNReal.ofReal_one]⟩
  let (i : ι) := hwd i
  apply Measure.pi_eq
  intro s hs
  have hS : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.pi (Set.toFinite _).countable (fun i _ => hs i)
  let f : ∀ i, E i → ℝ := fun i => (s i).indicator (u i)
  have hF (i) : Integrable (f i) (μ i) := (iu i).indicator (hs i)
  have hF₀ (i) (x : E i) : 0 ≤ f i x := Set.indicator_nonneg (fun x _ => hu i x) _
  have hpoint (x : ∀ i, E i) : (Set.pi Set.univ s).indicator (joint u) x = joint f x := by
    classical
    by_cases hx : x ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      have hex : ∃ i, x i ∉ s i := by
        by_contra! hh
        exact hx (fun i _ => hh i)
      obtain ⟨i,hi⟩ := hex
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact Set.indicator_of_notMem hi _
  rw [withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal
    ((joint_integrable μ u iu).restrict) (ae_of_all _ (joint_nonneg u hu)), ← integral_indicator hS]
  simp_rw [hpoint]
  unfold joint
  rw [integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hF₀ i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_apply _ (hs i), ← ofReal_integral_eq_lintegral_ofReal
    ((iu i).restrict) (ae_of_all _ (hu i)), ← integral_indicator (hs i)]

/-- Event comparison for actual density laws. This direct L¹ bound costs a
factor of two relative to the optimal total-variation normalization. -/
theorem event_diff_le_sqrt_cost {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (u v : Ω → ℝ) (iu : Integrable u μ) (iv : Integrable v μ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hU : (∫ x, u x ∂μ) = 1) (hV : (∫ x, v x ∂μ) = 1)
    (s : Set Ω) (hs : MeasurableSet s) :
    |((μ.withDensity (fun x => ENNReal.ofReal (u x))) s).toReal -
      ((μ.withDensity (fun x => ENNReal.ofReal (v x))) s).toReal| ≤
      2 * Real.sqrt (cost μ u v) := by
  let a := fun x => Real.sqrt (u x)-Real.sqrt (v x)
  let b := fun x => Real.sqrt (u x)+Real.sqrt (v x)
  have hA := Real.continuous_sqrt.comp_aestronglyMeasurable iu.aestronglyMeasurable
  have hB := Real.continuous_sqrt.comp_aestronglyMeasurable iv.aestronglyMeasurable
  have hA₂ : Integrable (fun x => a x^2) μ := (cost_affinity μ u v iu iv hu hv).1
  have hb0 (x) : 0 ≤ b x := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hb_le (x) : b x^2 ≤ 2*(u x+v x) := by
    dsimp [b]
    nlinarith only [sq_nonneg (a x), Real.sq_sqrt (hu x), Real.sq_sqrt (hv x),
      show a x = Real.sqrt (u x)-Real.sqrt (v x) by rfl]
  have hib : Integrable (fun x => b x^2) μ := (((iu.add iv).const_mul 2).mono'
    ((hA.add hB).pow 2) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hb_le x))
  have hL2a : MemLp a (ENNReal.ofReal 2) μ := by
    simpa [a,b,Pi.sub_def,Pi.add_def] using (memLp_two_iff_integrable_sq (hA.sub hB)).2 hA₂
  have hL2b : MemLp b (ENNReal.ofReal 2) μ := by
    simpa [a,b,Pi.sub_def,Pi.add_def] using (memLp_two_iff_integrable_sq (hA.add hB)).2 hib
  have hp : (2:ℝ).HolderConjugate 2 := by
    constructor <;> norm_num
  have hCS := integral_mul_norm_le_Lp_mul_Lq hp hL2a hL2b
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs] at hCS
  have hsqrt (z : ℝ) : √z = z ^ ((1:ℝ)/2) := Real.sqrt_eq_rpow z
  have hIab (x) : |a x| * |b x| = |u x-v x| := by
    rw [← abs_mul]
    congr 1
    dsimp [a,b]
    nlinarith only [Real.sq_sqrt (hu x),Real.sq_sqrt (hv x)]
  simp_rw [hIab] at hCS
  have hB4 : (∫ x, b x^2 ∂μ) ≤ 4 := by
    calc
      _ ≤ ∫ x, 2*(u x+v x) ∂μ := integral_mono hib ((iu.add iv).const_mul 2) hb_le
      _ = 4 := by rw [integral_const_mul, integral_add iu iv,hU,hV]; norm_num
  have hBroot : Real.sqrt (∫ x, b x^2 ∂μ) ≤ 2 := by
    calc
      _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hB4
      _ = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have hld : (∫ x, |u x-v x| ∂μ) ≤ 2*Real.sqrt (cost μ u v) := by
    calc
      _ ≤ Real.sqrt (cost μ u v)*Real.sqrt (∫ x, b x^2 ∂μ) := by simpa only [hsqrt,cost,RareStripHellinger.sqH,a] using hCS
      _ ≤ _ := by
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left hBroot (Real.sqrt_nonneg _)
  rw [withDensity_apply _ hs,withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal
    iu.restrict (ae_of_all _ hu), ← ofReal_integral_eq_lintegral_ofReal iv.restrict (ae_of_all _ hv),
    ENNReal.toReal_ofReal (integral_nonneg hu), ENNReal.toReal_ofReal (integral_nonneg hv),
    ← integral_sub iu.restrict iv.restrict]
  refine le_trans abs_integral_le_integral_abs (le_trans ?_ hld)
  exact setIntegral_le_integral ((iu.sub iv).abs) (ae_of_all _ fun x => abs_nonneg _)

/-- Replace the laws in the selected independent windows by background.
The actual product-law event error is bounded by the sum of *only* the
selected window costs; the untouched window laws may be non-null. -/
theorem strip_event_diff_le [DecidableEq ι] (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (u : ∀ i, E i → ℝ) (iu : ∀ i, Integrable (u i) (μ i))
    (hu : ∀ i x, 0 ≤ u i x) (hU : ∀ i, (∫ x, u i x ∂μ i) = 1)
    (strip : Finset ι) (s : Set (∀ i, E i)) (hs : MeasurableSet s) :
    let P := Measure.pi (fun i => (μ i).withDensity (fun x => ENNReal.ofReal (u i x)))
    let Pcut := Measure.pi (fun i => if i ∈ strip then μ i
        else (μ i).withDensity (fun x => ENNReal.ofReal (u i x)))
    |(P s).toReal-(Pcut s).toReal| ≤
      2*Real.sqrt (∑ i ∈ strip, cost (μ i) (u i) (fun _ => 1)) := by
  classical
  dsimp only
  let v : ∀ i, E i → ℝ := fun i x => if i ∈ strip then 1 else u i x
  have iv (i) : Integrable (v i) (μ i) := by dsimp [v]; split; exact integrable_const 1; exact iu i
  have hv (i) (x) : 0 ≤ v i x := by dsimp [v]; split; positivity; exact hu i x
  have hV (i) : (∫ x, v i x ∂μ i) = 1 := by
    by_cases hi : i ∈ strip
    · simp [v,hi]
    · simpa [v,hi] using hU i
  have he : (fun i => if i ∈ strip then μ i else
      (μ i).withDensity (fun x => ENNReal.ofReal (u i x))) =
      fun i => (μ i).withDensity (fun x => ENNReal.ofReal (v i x)) := by
    funext i
    by_cases hi : i ∈ strip
    · simp [v,hi,show (fun _ : E i => (1:ℝ≥0∞)) = 1 by rfl]
    · simp [v,hi]
  rw [he, pi_withDensity_joint μ u iu hu hU,pi_withDensity_joint μ v iv hv hV]
  refine le_trans (event_diff_le_sqrt_cost (Measure.pi μ) (joint u) (joint v)
    (joint_integrable μ u iu) (joint_integrable μ v iv) (joint_nonneg u hu) (joint_nonneg v hv)
    (joint_unit μ u hU) (joint_unit μ v hV) s hs) ?_
  have hsum : (∑ i, cost (μ i) (u i) (v i)) = ∑ i ∈ strip, cost (μ i) (u i) (fun _ => 1) := by
    symm
    calc
      _ = ∑ i, if i ∈ strip then cost (μ i) (u i) (fun _ => 1) else 0 := by
        rw [← Finset.sum_filter]
        simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ strip
        · simp [v,hi]
        · simp [v,hi,cost,RareStripHellinger.sqH]
  have hh := joint_cost_le μ u v iu iv hu hv hU hV
  rw [hsum] at hh
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) (by norm_num)

/-- The same interior overwrite, generated from common independent noise, maps
both unlabelled product laws; the selected strip bound survives rendering. -/
theorem rendered_strip_event_diff_le [DecidableEq ι] {Γ Y : Type*}
    [MeasurableSpace Γ] [MeasurableSpace Y] (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (u : ∀ i, E i → ℝ) (mU : ∀ i, Measurable (u i)) (iu : ∀ i, Integrable (u i) (μ i))
    (hu : ∀ i x, 0 ≤ u i x) (hU : ∀ i, (∫ x, u i x ∂μ i) = 1)
    (strip : Finset ι) (noise : Measure Γ) [IsProbabilityMeasure noise]
    (render : ((∀ i, E i) × Γ) → Y) (mrender : Measurable render) (s : Set Y) (hs : MeasurableSet s) :
    let P := Measure.pi (fun i => (μ i).withDensity (fun x => ENNReal.ofReal (u i x)))
    let Pcut := Measure.pi (fun i => if i ∈ strip then μ i
        else (μ i).withDensity (fun x => ENNReal.ofReal (u i x)))
    |((P.prod noise).map render s).toReal-((Pcut.prod noise).map render s).toReal| ≤
      2*Real.sqrt (∑ i ∈ strip, cost (μ i) (u i) (fun _ => 1)) := by
  classical
  dsimp only
  let v : ∀ i, E i → ℝ := fun i x => if i ∈ strip then 1 else u i x
  have iv (i) : Integrable (v i) (μ i) := by dsimp [v]; split; exact integrable_const 1; exact iu i
  have hv (i) (x) : 0 ≤ v i x := by dsimp [v]; split; positivity; exact hu i x
  have hV (i) : (∫ x, v i x ∂μ i) = 1 := by
    by_cases hi : i ∈ strip
    · simp [v,hi]
    · simpa [v,hi] using hU i
  have he : (fun i => if i ∈ strip then μ i else
      (μ i).withDensity (fun x => ENNReal.ofReal (u i x))) =
      fun i => (μ i).withDensity (fun x => ENNReal.ofReal (v i x)) := by
    funext i
    by_cases hi : i ∈ strip
    · simp [v,hi,show (fun _ : E i => (1:ℝ≥0∞)) = 1 by rfl]
    · simp [v,hi]
  have mV (i) : Measurable (v i) := by
    by_cases hi : i ∈ strip
    · simp [v,hi]
    · simpa [v,hi] using mU i
  have mjU : Measurable (joint u) :=
    Finset.measurable_prod _ (fun i _ => (mU i).comp (measurable_pi_apply i))
  have mjV : Measurable (joint v) :=
    Finset.measurable_prod _ (fun i _ => (mV i).comp (measurable_pi_apply i))
  rw [he, pi_withDensity_joint μ u iu hu hU,pi_withDensity_joint μ v iv hv hV,
    Measure.map_apply mrender hs,Measure.map_apply mrender hs,
    prod_withDensity_left mjU.ennreal_ofReal,prod_withDensity_left mjV.ennreal_ofReal]
  let U : ((∀ i, E i) × Γ) → ℝ := fun x => joint u x.1
  let V : ((∀ i, E i) × Γ) → ℝ := fun x => joint v x.1
  have it (f : (∀ i, E i) → ℝ) (hf : Integrable f (Measure.pi μ)) :
      Integrable (fun x : ((∀ i, E i) × Γ) => f x.1) ((Measure.pi μ).prod noise) := by
    simpa using hf.mul_prod (integrable_const (μ := noise) (1:ℝ))
  have int_eq (f : (∀ i, E i) → ℝ) :
      (∫ x : ((∀ i, E i) × Γ), f x.1 ∂((Measure.pi μ).prod noise)) = ∫ x, f x ∂Measure.pi μ := by
    have hn : (∫ _ : Γ, (1:ℝ) ∂noise) = 1 := by simp
    simpa only [mul_one,hn] using (integral_prod_mul (μ := Measure.pi μ) (ν := noise) f (fun _ : Γ => (1:ℝ)))
  have hU' : (∫ x, U x ∂((Measure.pi μ).prod noise)) = 1 :=
    (int_eq _).trans (joint_unit μ u hU)
  have hV' : (∫ x, V x ∂((Measure.pi μ).prod noise)) = 1 :=
    (int_eq _).trans (joint_unit μ v hV)
  refine le_trans (event_diff_le_sqrt_cost ((Measure.pi μ).prod noise) U V
    (it _ (joint_integrable μ u iu)) (it _ (joint_integrable μ v iv))
    (fun x => joint_nonneg u hu x.1) (fun x => joint_nonneg v hv x.1)
    hU' hV' _ (mrender hs)) ?_
  have hc : cost ((Measure.pi μ).prod noise) U V = cost (Measure.pi μ) (joint u) (joint v) :=
    int_eq (fun x => RareStripHellinger.sqH (joint u x) (joint v x))
  rw [hc]
  have hsum : (∑ i, cost (μ i) (u i) (v i)) = ∑ i ∈ strip, cost (μ i) (u i) (fun _ => 1) := by
    symm
    calc
      _ = ∑ i, if i ∈ strip then cost (μ i) (u i) (fun _ => 1) else 0 := by
        rw [← Finset.sum_filter]
        simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ strip
        · simp [v,hi]
        · simp [v,hi,cost,RareStripHellinger.sqH]
  have hh := joint_cost_le μ u v iu iv hu hv hU hV
  rw [hsum] at hh
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) (by norm_num)

end
end RareRawProductStrip
