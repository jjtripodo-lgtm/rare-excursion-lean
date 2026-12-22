module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory Set
namespace RareLeCamQuantization

/-- L1 cost of replacing a likelihood by its average on one finite-measure
cell is at most twice the cost of any constant approximation on that cell.
A null cell can be assigned any reconstruction law and has zero mass. -/
theorem integral_abs_sub_cellAverage_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Integrable f μ)
    (c : ℝ) (hμ : μ.real univ ≠ 0) :
    (∫ x, |f x - ((∫ u, f u ∂μ) / μ.real univ)| ∂μ)
      ≤ 2 * (∫ x, |f x - c| ∂μ) := by
  let a := (∫ u, f u ∂μ) / μ.real univ
  have ha : μ.real univ * a = ∫ u, f u ∂μ := by
    dsimp [a]
    field_simp
  have hμ₀ : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  have hi : Integrable (fun x => f x - c) μ := hf.sub (integrable_const c)
  have h₁ : μ.real univ * |a-c| ≤ ∫ x, |f x - c| ∂μ := by
    have hh := abs_integral_le_integral_abs (μ := μ) (f := fun x => f x-c)
    rw [integral_sub hf (integrable_const c), integral_const, smul_eq_mul] at hh
    rw [← abs_of_nonneg hμ₀, ← abs_mul, mul_sub, ha]
    exact hh
  change (∫ x, |f x - a| ∂μ) ≤ _
  calc
    _ ≤ ∫ x, |f x - c| + |a - c| ∂μ := by
      apply integral_mono ((hf.sub (integrable_const a)).abs)
        (hi.abs.add (integrable_const _))
      intro x
      calc
        |f x - a| = |(f x - c) + (c - a)| := by congr 1; ring
        _ ≤ |f x-c| + |c-a| := abs_add_le _ _
        _ = _ := by simp [Pi.add_apply, abs_sub_comm c a]
    _ ≤ _ := by
      rw [integral_add hi.abs (integrable_const _), integral_const, smul_eq_mul]
      linarith

theorem finite_quantization_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (r : Ω → ι) (c : ι → ℝ)
    (hr : ∀ i, MeasurableSet {x | r x = i})
    (hf : Integrable f μ) :
    (∫ x, |f x - ((∫ u in {u | r u = r x}, f u ∂μ) / μ.real {u | r u = r x})| ∂μ)
      ≤ 2 * (∫ x, |f x-c (r x)| ∂μ) := by
  classical
  let s : ι → Set Ω := fun i => {x | r x = i}
  have hu : (⋃ i ∈ (Finset.univ : Finset ι), s i) = Set.univ := by
    ext x
    simp [s]
  have hd : (↑(Finset.univ : Finset ι) : Set ι).Pairwise (Function.onFun Disjoint s) := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hi' hj'
    exact hij (hi'.symm.trans hj')
  let a : ι → ℝ := fun i => (∫ u in s i, f u ∂μ) / μ.real (s i)
  change (∫ x, |f x - a (r x)| ∂μ) ≤ 2 * (∫ x, |f x - c (r x)| ∂μ)
  have hInt (k : ι → ℝ) : Integrable (fun x => |f x - k (r x)|) μ := by
    have hk : (fun x => |f x - k (r x)|) =
        fun x => ∑ i, (s i).indicator (fun x => |f x-k i|) x := by
      funext x
      rw [Finset.sum_eq_single (r x)]
      · simp [s]
      · intro j _ hj
        rw [Set.indicator_of_notMem]
        exact fun he => hj he.symm
      · simp
    rw [hk]
    exact integrable_finsetSum Finset.univ
      (fun i _ => ((hf.sub (integrable_const (k i))).abs).indicator (hr i))
  have ha := hInt a
  have hc := hInt c
  have split (g : Ω → ℝ) (hg : Integrable g μ) :
      (∫ x, g x ∂μ) = ∑ i, ∫ x in s i, g x ∂μ := by
    have hh : (∫ x in ⋃ i ∈ (Finset.univ : Finset ι), s i, g x ∂μ) =
        ∑ i, ∫ x in s i, g x ∂μ :=
      integral_biUnion_finset (f := g) (μ := μ) Finset.univ
        (fun i _ => hr i) hd (fun _ _ => hg.integrableOn)
    rwa [hu, Measure.restrict_univ] at hh
  rw [split _ ha, split _ hc, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs₁ : (∫ x in s i, |f x-a (r x)| ∂μ) = ∫ x in s i, |f x-a i| ∂μ :=
    setIntegral_congr_fun (hr i) fun x hx => by change r x = i at hx; rw [hx]
  have hs₂ : (∫ x in s i, |f x-c (r x)| ∂μ) = ∫ x in s i, |f x-c i| ∂μ :=
    setIntegral_congr_fun (hr i) fun x hx => by change r x = i at hx; rw [hx]
  rw [hs₁, hs₂]
  by_cases hn : μ.real (s i) = 0
  · have hz : μ.restrict (s i) = 0 :=
      Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp hn)
    simp [hz]
  · have hz : (μ.restrict (s i)).real Set.univ = μ.real (s i) := by
      simp [Measure.real, Measure.restrict_apply MeasurableSet.univ]
    simpa only [a, hz] using
      integral_abs_sub_cellAverage_le (μ.restrict (s i)) f hf.integrableOn
        (c i) (by simpa only [hz] using hn)

/-- Bounded-test transport through a common finite grid. The response on each
positive-mass bin is its conditional null average; null bins use the supplied
bounded fallback response. The coefficient vector p may come from a different
experiment. -/
theorem finite_grid_test_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f g : Ω → ℝ) (r : Ω → ι)
    (c p : ι → ℝ) (fallback : ℝ)
    (hr : ∀ i, MeasurableSet {x | r x = i})
    (hf : Integrable f μ) (hg : Measurable g) (hgb : ∀ x, |g x| ≤ 1)
    (hfb : |fallback| ≤ 1) :
    let s := fun i => {x | r x = i}
    let q := fun i => ∫ x in s i, f x ∂μ
    let b := fun i => if μ.real (s i) = 0 then fallback
                       else (∫ x in s i, g x ∂μ) / μ.real (s i)
    |(∫ x, f x * g x ∂μ) - ∑ i, p i * b i| ≤
      2 * (∫ x, |f x - c (r x)| ∂μ) + ∑ i, |q i - p i| := by
  classical
  dsimp only
  let s : ι → Set Ω := fun i => {x | r x = i}
  let q : ι → ℝ := fun i => ∫ x in s i, f x ∂μ
  let a : ι → ℝ := fun i => q i / μ.real (s i)
  let b : ι → ℝ := fun i => if μ.real (s i) = 0 then fallback
                       else (∫ x in s i, g x ∂μ) / μ.real (s i)
  change |(∫ x, f x * g x ∂μ) - ∑ i, p i * b i| ≤ _ + ∑ i, |q i - p i|
  have hGI : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hgb x)
  have hI : Integrable (fun x => f x * g x) μ := hf.mul_bdd hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hgb x)
  have hu : (⋃ i ∈ (Finset.univ : Finset ι), s i) = Set.univ := by ext x; simp [s]
  have hd : (↑(Finset.univ : Finset ι) : Set ι).Pairwise (Function.onFun Disjoint s) := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hi' hj'
    exact hij (hi'.symm.trans hj')
  have split (k : Ω → ℝ) (hk : Integrable k μ) :
      (∫ x, k x ∂μ) = ∑ i, ∫ x in s i, k x ∂μ := by
    have hh : (∫ x in ⋃ i ∈ (Finset.univ : Finset ι), s i, k x ∂μ) =
        ∑ i, ∫ x in s i, k x ∂μ :=
      integral_biUnion_finset (f := k) (μ := μ) Finset.univ
        (fun i _ => hr i) hd (fun _ _ => hk.integrableOn)
    rwa [hu, Measure.restrict_univ] at hh
  have hF (i : ι) : q i * b i = a i * (∫ x in s i, g x ∂μ) := by
    by_cases hn : μ.real (s i) = 0
    · have hz : μ.restrict (s i) = 0 :=
        Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp hn)
      simp [a, b, q, hz, hn]
    · simp only [a, b, ite_eq_right hn]
      ring
  have hB (i : ι) : |b i| ≤ 1 := by
    by_cases hn : μ.real (s i) = 0
    · simpa [b, hn] using hfb
    · have hp : 0 < μ.real (s i) := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hn)
      simp only [b, ite_eq_right hn, abs_div, abs_of_pos hp]
      apply (div_le_iff₀ hp).mpr
      rw [one_mul]
      calc
        _ ≤ ∫ x in s i, |g x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ in s i, (1 : ℝ) ∂μ := integral_mono hGI.abs.integrableOn
          (integrable_const _) hgb
        _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have hL (i : ι) :
      |(∫ x in s i, f x*g x ∂μ) - q i * b i| ≤
        (∫ x in s i, |f x-a i| ∂μ) := by
    rw [hF, ← integral_const_mul, ← integral_sub hI.integrableOn
      ((hGI.const_mul (a i)).integrableOn)]
    apply (abs_integral_le_integral_abs).trans
    apply integral_mono (hI.sub (hGI.const_mul (a i))).abs.integrableOn
      ((hf.sub (integrable_const (a i))).abs.integrableOn)
    intro x
    change |f x*g x - a i*g x| ≤ |f x-a i|
    rw [← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hgb x)
  have hInt : Integrable (fun x => |f x-a (r x)|) μ := by
    have hk : (fun x => |f x - a (r x)|) =
        fun x => ∑ i, (s i).indicator (fun x => |f x-a i|) x := by
      funext x
      rw [Finset.sum_eq_single (r x)]
      · simp [s]
      · intro j _ hj
        rw [Set.indicator_of_notMem]
        exact fun he => hj he.symm
      · simp
    rw [hk]
    exact integrable_finsetSum Finset.univ
      (fun i _ => ((hf.sub (integrable_const (a i))).abs).indicator (hr i))
  have hBox : |(∫ x, f x * g x ∂μ) - ∑ i, q i * b i| ≤
      2 * (∫ x, |f x-c (r x)| ∂μ) := by
    rw [split _ hI, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |(∫ x in s i, f x*g x ∂μ) - q i*b i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∫ x in s i, |f x-a i| ∂μ := Finset.sum_le_sum fun i _ => hL i
      _ = ∫ x, |f x-a (r x)| ∂μ := by
        rw [split _ hInt]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact setIntegral_congr_fun (hr i) fun x hx => by change r x = i at hx; rw [hx]
      _ ≤ _ := finite_quantization_bound μ f r c hr hf
  have hD : |(∑ i, q i*b i)-(∑ i, p i*b i)| ≤ ∑ i, |q i-p i| := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hB i)
  calc
    _ = |((∫ x, f x*g x ∂μ) - ∑ i, q i*b i) +
        ((∑ i, q i*b i)-(∑ i, p i*b i))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hBox hD)



/-- UI of each coordinate bounds overflow weighted by any other coordinate. -/
theorem joint_overflow_mass_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (L : ι → Ω → ℝ)
    (hmeas : ∀ j, Measurable (L j)) (hI : ∀ j, Integrable (L j) μ)
    (hn : ∀ j x, 0 ≤ L j x) (hmean : ∀ j, ∫ x, L j x ∂μ = 1)
    (i : ι) {K M : ℝ} (hK : 0 ≤ K) (hM : 0 < M) :
    (∫ x in {x | ∃ j, M < L j x}, L i x ∂μ) ≤
      (∫ x in {x | K < L i x}, L i x ∂μ) + K * Fintype.card ι / M := by
  classical
  let S : Set Ω := {x | ∃ j, M < L j x}
  let T : Set Ω := {x | K < L i x}
  have hS : MeasurableSet S := by
    have hEq : S = ⋃ j, {x | M < L j x} := by ext x; simp [S]
    rw [hEq]
    exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (hmeas j)
  have hT : MeasurableSet T := measurableSet_lt measurable_const (hmeas i)
  have hSum : Integrable (fun x => ∑ j, L j x) μ :=
    integrable_finsetSum Finset.univ (fun j _ => hI j)
  have hP : (∫ x, S.indicator (fun _ => M) x ∂μ) ≤ Fintype.card ι := by
    calc
      _ ≤ ∫ x, ∑ j, L j x ∂μ := by
        apply integral_mono ((integrable_const M).indicator hS) hSum
        intro x
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx]
          obtain ⟨j,hj⟩ := hx
          exact (le_of_lt hj).trans (Finset.single_le_sum (fun j _ => hn j x) (Finset.mem_univ j))
        · rw [Set.indicator_of_notMem hx]
          exact Finset.sum_nonneg fun j _ => hn j x
      _ = _ := by simp [integral_finsetSum, hI, hmean]
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul] at hP
  have hMass : μ.real S ≤ (Fintype.card ι : ℝ) / M :=
    (le_div_iff₀ hM).mpr hP
  change (∫ x in S, L i x ∂μ) ≤ (∫ x in T, L i x ∂μ) + _
  rw [← integral_indicator hS, ← integral_indicator hT]
  calc
    _ ≤ ∫ x, T.indicator (L i) x + S.indicator (fun _ => K) x ∂μ := by
      apply integral_mono ((hI i).indicator hS)
        (((hI i).indicator hT).add ((integrable_const K).indicator hS))
      intro x
      change S.indicator (L i) x ≤ T.indicator (L i) x + S.indicator (fun _ => K) x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        by_cases ht : x ∈ T
        · rw [Set.indicator_of_mem ht]
          linarith
        · rw [Set.indicator_of_notMem ht, zero_add]
          exact le_of_not_gt ht
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, add_zero]
        exact Set.indicator_nonneg (fun x _ => hn i x) x
    _ ≤ _ := by
      rw [integral_add ((hI i).indicator hT) ((integrable_const K).indicator hS),
        integral_indicator hS, setIntegral_const, smul_eq_mul]
      rw [mul_comm _ K, mul_div_assoc]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hMass hK) _

end RareLeCamQuantization
