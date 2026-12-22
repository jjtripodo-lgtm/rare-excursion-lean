module

public import RareLeCamQuantization
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
namespace RareLeCamQuantization

theorem center_mass_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Set Ω) (hs : MeasurableSet s) (f : Ω → ℝ)
    (hf : Integrable f μ) (c ε : ℝ)
    (h : ∀ x ∈ s, |f x-c| ≤ ε) :
    |(∫ x in s, f x ∂μ) - μ.real s*c| ≤ μ.real s*ε := by
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_sub hf.integrableOn (integrable_const _)]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← smul_eq_mul, ← setIntegral_const]
  apply integral_mono_ae (hf.sub (integrable_const c)).abs.integrableOn (integrable_const ε)
  exact ae_restrict_of_forall_mem hs h

theorem finite_cell_split {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (r : Ω → ι) (hr : ∀ i, MeasurableSet {x | r x = i})
    (f : Ω → ℝ) (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ i, ∫ x in {x | r x = i}, f x ∂μ := by
  classical
  let s : ι → Set Ω := fun i => {x | r x = i}
  have hu : (⋃ i ∈ (Finset.univ : Finset ι), s i) = Set.univ := by
    ext x
    simp [s]
  have hd : (↑(Finset.univ : Finset ι) : Set ι).Pairwise (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hi hj
    exact hij (hi.symm.trans hj)
  have hh : (∫ x in ⋃ i ∈ (Finset.univ : Finset ι), s i, f x ∂μ) =
      ∑ i, ∫ x in s i, f x ∂μ :=
    integral_biUnion_finset (f := f) (μ := μ) Finset.univ
      (fun i _ => hr i) hd (fun _ _ => hf.integrableOn)
  rwa [hu, Measure.restrict_univ] at hh

theorem finite_quantizer_error {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Ω → ι) (o : ι)
    (hr : ∀ i, MeasurableSet {x | r x = i}) (f : Ω → ℝ)
    (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    (c : ι → ℝ) (hc : c o = 0) (ε : ℝ) (hε : 0 ≤ ε)
    (hclose : ∀ x, r x ≠ o → |f x - c (r x)| ≤ ε) :
    (∫ x, |f x - c (r x)| ∂μ) ≤ ε + ∫ x in {x | r x = o}, f x ∂μ := by
  classical
  let s : ι → Set Ω := fun i => {x | r x = i}
  have hk : (fun x => |f x - c (r x)|) =
      fun x => ∑ i, (s i).indicator (fun x => |f x-c i|) x := by
    funext x
    rw [Finset.sum_eq_single (r x)]
    · simp [s]
    · intro j _ hj
      rw [Set.indicator_of_notMem]
      exact fun he => hj he.symm
    · simp
  have hi : Integrable (fun x => |f x-c (r x)|) μ := by
    rw [hk]
    exact integrable_finsetSum Finset.univ
      (fun i _ => ((hf.sub (integrable_const (c i))).abs).indicator (hr i))
  rw [← integral_indicator (hr o)]
  calc
    _ ≤ ∫ x, ε + (s o).indicator f x ∂μ := by
      apply integral_mono hi ((integrable_const ε).add (hf.indicator (hr o)))
      intro x
      change |f x-c (r x)| ≤ ε + (s o).indicator f x
      by_cases h : r x = o
      · rw [Set.indicator_of_mem h, h, hc, sub_zero, abs_of_nonneg (hn x)]
        linarith
      · rw [Set.indicator_of_notMem h, add_zero]
        exact hclose x h
    _ = _ := by rw [integral_add (integrable_const ε) (hf.indicator (hr o)), integral_const]
                simp
/-- Full weighted discrepancy on common labels, with the overflow count recovered
by normalization. Only the unweighted interior mass differences appear. -/
theorem weighted_cell_count_bound {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [Fintype ι] [DecidableEq ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (r : Ω → ι) (t : Ξ → ι) (o : ι)
    (hr : ∀ i, MeasurableSet {x | r x = i}) (ht : ∀ i, MeasurableSet {x | t x = i})
    (f : Ω → ℝ) (g : Ξ → ℝ) (hf : Integrable f μ) (hg : Integrable g ν)
    (hf₁ : ∫ x, f x ∂μ = 1) (hg₁ : ∫ x, g x ∂ν = 1)
    (c : ι → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hc : ∀ x, r x ≠ o → |f x-c (r x)| ≤ ε)
    (hd : ∀ x, t x ≠ o → |g x-c (t x)| ≤ ε) :
    (∑ i, |(∫ x in {x | r x = i}, f x ∂μ) - ∫ x in {x | t x = i}, g x ∂ν|)
      ≤ 4 * ε + 2 * ∑ i ∈ (Finset.univ.erase o),
        |c i| * |μ.real {x | r x = i} - ν.real {x | t x = i}| := by
  let q : ι → ℝ := fun i => ∫ x in {x | r x = i}, f x ∂μ
  let p : ι → ℝ := fun i => ∫ x in {x | t x = i}, g x ∂ν
  let a : ι → ℝ := fun i => μ.real {x | r x = i}
  let b : ι → ℝ := fun i => ν.real {x | t x = i}
  let I : Finset ι := Finset.univ.erase o
  change (∑ i, |q i-p i|) ≤ 4 * ε + 2 * ∑ i ∈ I, |c i| * |a i-b i|
  have hq : ∑ i, q i = 1 := (finite_cell_split μ r hr f hf).symm.trans hf₁
  have hp : ∑ i, p i = 1 := (finite_cell_split ν t ht g hg).symm.trans hg₁
  have ha : ∑ i, a i = 1 := by
    simpa [integral_const, Measure.real, a, Measure.restrict_apply MeasurableSet.univ]
      using (finite_cell_split μ r hr (fun _ => (1:ℝ)) (integrable_const _)).symm
  have hb : ∑ i, b i = 1 := by
    simpa [integral_const, Measure.real, b, Measure.restrict_apply MeasurableSet.univ]
      using (finite_cell_split ν t ht (fun _ => (1:ℝ)) (integrable_const _)).symm
  have h1 (i : ι) (hi : i ∈ I) :
      |q i-a i*c i| ≤ a i*ε := by
    apply center_mass_error μ _ (hr i) f hf (c i) ε
    intro x hx
    change r x = i at hx
    rw [← hx]
    exact hc x (fun he => (Finset.mem_erase.1 hi).1 (hx.symm.trans he))
  have h2 (i : ι) (hi : i ∈ I) :
      |p i-b i*c i| ≤ b i*ε := by
    apply center_mass_error ν _ (ht i) g hg (c i) ε
    intro x hx
    change t x = i at hx
    rw [← hx]
    exact hd x (fun he => (Finset.mem_erase.1 hi).1 (hx.symm.trans he))
  have hs (i : ι) (hi : i ∈ I) :
      |q i-p i| ≤ |c i| * |a i-b i| + (a i*ε+b i*ε) := by
    rw [show q i-p i=(a i-b i)*c i+((q i-a i*c i)+(b i*c i-p i)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, mul_comm |a i-b i|]
    have he : |b i*c i-p i| ≤ b i*ε := by rw [abs_sub_comm]; exact h2 i hi
    exact add_le_add_right ((abs_add_le _ _).trans (add_le_add (h1 i hi) he)) _
  have hn (i : ι) : 0 ≤ a i ∧ 0 ≤ b i := ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩
  have hu (k : ι → ℝ) : (∑ i ∈ I, k i) + k o = ∑ i, k i :=
    Finset.sum_erase_add _ _ (Finset.mem_univ o)
  have hA : ∑ i ∈ I, a i ≤ 1 := by linarith [hu a, (hn o).1]
  have hB : ∑ i ∈ I, b i ≤ 1 := by linarith [hu b, (hn o).2]
  have hinner : (∑ i ∈ I, |q i-p i|) ≤ (∑ i ∈ I, |c i| * |a i-b i|) + 2*ε := by
    refine (Finset.sum_le_sum hs).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
    linarith [mul_le_mul_of_nonneg_right hA hε, mul_le_mul_of_nonneg_right hB hε]
  have htail : q o-p o = -(∑ i ∈ I, (q i-p i)) := by
    rw [Finset.sum_sub_distrib]
    linarith [hu q, hu p]
  have hTailBound : |q o-p o| ≤ ∑ i ∈ I, |q i-p i| := by
    rw [htail, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  linarith [hu (fun i => |q i-p i|)]
noncomputable def gridResponse {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (r : Ω → ι) (T : Ω → ℝ) (i : ι) : ℝ :=
  if μ.real {x | r x = i} = 0 then ∫ x, T x ∂μ
  else (∫ x in {x | r x = i}, T x ∂μ) / μ.real {x | r x = i}

/-- Actual randomized grid reconstruction, controlled by unweighted box counts. -/
theorem grid_reconstruction_of_counts {Ω Ξ ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (r : Ω → ι) (t : Ξ → ι) (o : ι)
    (hr : ∀ i, MeasurableSet {x | r x = i}) (ht : ∀ i, MeasurableSet {x | t x = i})
    (f : Ω → ℝ) (g : Ξ → ℝ) (hf : Integrable f μ) (hg : Integrable g ν)
    (hfn : ∀ x, 0 ≤ f x) (hf₁ : ∫ x, f x ∂μ = 1) (hg₁ : ∫ x, g x ∂ν = 1)
    (c : ι → ℝ) (hco : c o = 0) (ε : ℝ) (hε : 0 ≤ ε)
    (hcf : ∀ x, r x ≠ o → |f x-c (r x)| ≤ ε)
    (hcg : ∀ x, t x ≠ o → |g x-c (t x)| ≤ ε)
    (T : Ω → ℝ) (hT : Measurable T) (hTB : ∀ x, |T x| ≤ 1) :
    |(∫ x, f x*T x ∂μ) -
      ∑ i, (∫ x in {x | t x = i}, g x ∂ν) * gridResponse μ r T i|
      ≤ 6*ε + 2*(∫ x in {x | r x = o}, f x ∂μ)
        + 2*∑ i ∈ (Finset.univ.erase o),
          |c i| * |μ.real {x | r x = i}-ν.real {x | t x = i}| := by
  have hInt : Integrable (fun x => |T x|) μ :=
    Integrable.of_bound (continuous_abs.measurable.comp hT).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, abs_abs] using hTB x)
  have hFB : |∫ x, T x ∂μ| ≤ 1 := by
    refine abs_integral_le_integral_abs.trans ?_
    simpa using integral_mono hInt (integrable_const (1:ℝ)) hTB
  have H := finite_grid_test_bound μ f T r c (fun i => ∫ x in {x | t x = i}, g x ∂ν)
    (∫ x, T x ∂μ) hr hf hT hTB hFB
  change |(∫ x, f x*T x ∂μ) -
      ∑ i, (∫ x in {x | t x = i}, g x ∂ν) * gridResponse μ r T i| ≤ _ at H
  linarith [finite_quantizer_error μ r o hr f hf hfn c hco ε hε hcf,
    weighted_cell_count_bound μ ν r t o hr ht f g hf hg hf₁ hg₁ c ε hε hcf hcg]
theorem eventual_grid_reconstruction {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ξ ι J : Type*} [MeasurableSpace Ξ] [Fintype ι] [DecidableEq ι] [Finite J]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (r : ∀ n, Ω n → ι) (t : Ξ → ι) (o : ι)
    (hr : ∀ n i, MeasurableSet {x | r n x = i}) (ht : ∀ i, MeasurableSet {x | t x = i})
    (f : ∀ n, J → Ω n → ℝ) (g : J → Ξ → ℝ)
    (hf : ∀ n j, Integrable (f n j) (μ n)) (hg : ∀ j, Integrable (g j) ν)
    (hfn : ∀ n j x, 0 ≤ f n j x) (hgn : ∀ j x, 0 ≤ g j x)
    (hf₁ : ∀ n j, (∫ x, f n j x ∂(μ n)) = 1) (hg₁ : ∀ j, (∫ x, g j x ∂ν) = 1)
    (c : J → ι → ℝ) (hco : ∀ j, c j o = 0) (ε : ℝ) (hε : 0 < ε)
    (hcf : ∀ᶠ n in atTop, ∀ j x, r n x ≠ o → |f n j x-c j (r n x)| ≤ ε)
    (hcg : ∀ j x, t x ≠ o → |g j x-c j (t x)| ≤ ε)
    (hfO : ∀ᶠ n in atTop, ∀ j, (∫ x in {x | r n x = o}, f n j x ∂(μ n)) ≤ ε)
    (hgO : ∀ j, (∫ x in {x | t x = o}, g j x ∂ν) ≤ ε)
    (hMass : ∀ i ≠ o, Tendsto (fun n => (μ n).real {x | r n x = i}) atTop
      (𝓝 (ν.real {x | t x = i}))) :
    ∀ᶠ n in atTop, ∀ j,
      (∀ T : Ω n → ℝ, Measurable T → (∀ x, |T x| ≤ 1) →
        |(∫ x, f n j x*T x ∂(μ n)) -
          ∑ i, (∫ x in {x | t x = i}, g j x ∂ν) * gridResponse (μ n) (r n) T i| ≤ 9*ε)
      ∧
      (∀ T : Ξ → ℝ, Measurable T → (∀ x, |T x| ≤ 1) →
        |(∫ x, g j x*T x ∂ν) -
          ∑ i, (∫ x in {x | r n x = i}, f n j x ∂(μ n)) * gridResponse ν t T i| ≤ 9*ε) := by
  let I := (Finset.univ : Finset ι).erase o
  let W := fun j n => ∑ i ∈ I, |c j i| * |(μ n).real {x | r n x = i}-ν.real {x | t x = i}|
  have hW (j : J) : Tendsto (W j) atTop (𝓝 0) := by
    dsimp [W]
    have HH (i : ι) (hi : i ∈ I) :
        Tendsto (fun n => |c j i| * |(μ n).real {x | r n x = i}-ν.real {x | t x = i}|)
          atTop (𝓝 (0 : ℝ)) := by
      have h := (hMass i (Finset.mem_erase.1 hi).1).sub
        (tendsto_const_nhds (x := ν.real {x | t x = i}))
      simpa only [sub_self, abs_zero, mul_zero] using
        (tendsto_const_nhds (x := |c j i|)).mul h.abs
    have hk := tendsto_finsetSum I HH
    simpa only [Finset.sum_const_zero] using hk
  have hEW : ∀ᶠ n in atTop, ∀ j, W j n ≤ ε/2 := by
    rw [Filter.eventually_all]
    intro j
    exact ((tendsto_order.1 (hW j)).2 _ (by linarith)).mono fun _ h => le_of_lt h
  filter_upwards [hcf, hfO, hEW] with n hCF hOF hCW
  intro j
  constructor
  · intro T hT hTB
    have h := grid_reconstruction_of_counts (μ n) ν (r n) t o (hr n) ht
      (f n j) (g j) (hf n j) (hg j) (hfn n j) (hf₁ n j) (hg₁ j) (c j)
      (hco j) ε hε.le (hCF j) (hcg j) T hT hTB
    exact h.trans (by linarith [hOF j, hCW j])
  · intro T hT hTB
    have h := grid_reconstruction_of_counts ν (μ n) t (r n) o ht (hr n)
      (g j) (f n j) (hg j) (hf n j) (hgn j) (hg₁ j) (hf₁ n j) (c j)
      (hco j) ε hε.le (hcg j) (hCF j) T hT hTB
    exact h.trans (by
      simp_rw [abs_sub_comm (ν.real _)]
      linarith [hgO j, hCW j])
end RareLeCamQuantization
