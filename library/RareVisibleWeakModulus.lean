module

public import RareLeCamWeakUI
public import RareRawProductStrip
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

open MeasureTheory Filter Set
namespace RareVisibleWeakModulus

theorem positive_affinity_lower_of_log_tests {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ξ : Type*} [MeasurableSpace Ξ] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (f : ∀ n, Ω n → ℝ) (g : Ξ → ℝ)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hI : ∀ n, Integrable (fun ω => Real.exp (f n ω/2)) (μ n))
    (hw : ∀ q : ℝ → ℝ, Continuous q → (∃ B : ℝ, ∀ x, |q x| ≤ B) →
      Tendsto (fun n => ∫ x, q (f n x) ∂μ n) atTop (nhds (∫ x, q (g x) ∂ν))) :
    ∃ c > 0, ∀ᶠ n in atTop, c ≤ ∫ x, Real.exp (f n x/2) ∂μ n := by
  let q (x : ℝ) := min 1 (Real.exp (x/2))
  have hq : Continuous q := continuous_const.min ((continuous_id.div_const 2).rexp)
  have hpos (x : ℝ) : 0 < q x := lt_min one_pos (Real.exp_pos _)
  have hb (x : ℝ) : |q x| ≤ 1 := by rw [abs_of_pos (hpos x)]; exact min_le_left _ _
  have hi : Integrable (fun x => q (g x)) ν :=
    (integrable_const (1 : ℝ)).mono' (hq.measurable.comp hg).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb (g x))
  have hp : 0 < ∫ x, q (g x) ∂ν := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hpos (g x)).le) hi]
    have hs : Function.support (fun x => q (g x)) = univ := by
      ext x
      simp [(hpos (g x)).ne']
    rw [hs, measure_univ]
    exact zero_lt_one
  refine ⟨(∫ x, q (g x) ∂ν)/2, by linarith, ?_⟩
  have ht := (tendsto_order.1 (hw q hq ⟨1,hb⟩)).1 ((∫ x, q (g x) ∂ν)/2) (by linarith)
  filter_upwards [ht] with n hn
  exact hn.le.trans (integral_mono
    ((integrable_const (1 : ℝ)).mono' (hq.measurable.comp (hf n)).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb (f n x)))
    (hI n) (fun _ => min_le_right _ _))

theorem limiting_L1_bound_of_log_tests {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ξ : Type*} [MeasurableSpace Ξ] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (f g : ∀ n, Ω n → ℝ) (f₀ g₀ : Ξ → ℝ)
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hf₀ : Measurable f₀) (hg₀ : Measurable g₀)
    (hi : ∀ n, Integrable (fun x => |Real.exp (f n x)-Real.exp (g n x)|) (μ n))
    (hi₀ : Integrable (fun x => |Real.exp (f₀ x)-Real.exp (g₀ x)|) ν)
    (hw : ∀ q : ℝ × ℝ → ℝ, Continuous q → (∃ B : ℝ, ∀ x, |q x| ≤ B) →
      Tendsto (fun n => ∫ x, q (f n x,g n x) ∂μ n) atTop
        (nhds (∫ x, q (f₀ x,g₀ x) ∂ν)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (∫ x, |Real.exp (f n x)-Real.exp (g n x)| ∂μ n) ≤ B) :
    (∫ x, |Real.exp (f₀ x)-Real.exp (g₀ x)| ∂ν) ≤ B := by
  let q (M : ℝ) (x : ℝ × ℝ) := min |Real.exp x.1 - Real.exp x.2| M
  have hq (M : ℝ) : Continuous (q M) :=
    (continuous_fst.rexp.sub continuous_snd.rexp).abs.min continuous_const
  have hbound (M : ℝ) (hM : 0 ≤ M) (x : ℝ × ℝ) : |q M x| ≤ M := by
    unfold q
    rw [abs_of_nonneg (le_min (abs_nonneg _) hM)]
    exact min_le_right _ _
  have hfam (M : ℝ) (hM : 0 ≤ M) : ∫ x, q M (f₀ x,g₀ x) ∂ν ≤ B := by
    apply le_of_tendsto (hw (q M) (hq M) ⟨M,hbound M hM⟩)
    filter_upwards [hB] with n hn
    refine (integral_mono ((integrable_const M).mono'
      ((hq M).measurable.comp ((hf n).prodMk (hg n))).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hbound M hM (f n x,g n x)))
      (hi n) (fun _ => min_le_left _ _)).trans hn
  exact le_of_tendsto
    (RareLeCamQuantization.clip_mean_tendsto ν _ (continuous_abs.measurable.comp (hf₀.exp.sub hg₀.exp)) hi₀ (fun _ => abs_nonneg _))
    ((eventually_ge_atTop (0 : ℝ)).mono fun M hm => hfam M hm)

open RareHellingerProduct

theorem likelihood_L1_le_sqrt_cost {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (u v : Ω → ℝ) (iu : Integrable u μ) (iv : Integrable v μ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hU : (∫ x, u x ∂μ) = 1) (hV : (∫ x, v x ∂μ) = 1)
    : (∫ x, |u x-v x| ∂μ) ≤ 2*Real.sqrt (cost μ u v) := by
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
  exact hld

end RareVisibleWeakModulus
