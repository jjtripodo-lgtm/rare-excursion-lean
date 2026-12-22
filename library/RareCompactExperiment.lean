module

public import RareGridMain
public import RareVisibleCompactBridge

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory
namespace RareCompactExperiment
open RareGridComparison

theorem kernel_weighted_real {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (K : Kernel Ω Ξ) [IsMarkovKernel K]
    (f : Ω → ℝ) (hf : Integrable f μ) (mf : Measurable f) (nf : ∀ w, 0 ≤ f w)
    {S : Set Ξ} (hS : MeasurableSet S) :
    (K ∘ₘ reweight μ f).real S = ∫ w, f w * (K w).real S ∂μ := by
  let g (w : Ω) := (K w).real S
  have mg : Measurable g := (K.measurable_coe hS).ennreal_toReal
  have hK (w : Ω) : (K w) S ≤ 1 := by
    rw [← measure_univ (μ := K w)]
    exact measure_mono (subset_univ S)
  have ng (w : Ω) : 0 ≤ g w := ENNReal.toReal_nonneg
  have hg (w : Ω) : g w ≤ 1 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hK w)
  have hi := hf.mul_bdd mg.aestronglyMeasurable (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (ng w)]; exact hg w)
  have hEq (w : Ω) : ENNReal.ofReal (g w) = K w S :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [Measure.real,Measure.bind_apply hS (Kernel.aemeasurable _),reweight,
    lintegral_withDensity_eq_lintegral_mul _ mf.ennreal_ofReal (K.measurable_coe hS)]
  simp_rw [← hEq, Pi.mul_apply, ← ENNReal.ofReal_mul (nf _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun w => mul_nonneg (nf w) (ng w)),
    ENNReal.toReal_ofReal (integral_nonneg fun w => mul_nonneg (nf w) (ng w))]

theorem kernel_L1 {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (K : Kernel Ω Ξ) [IsMarkovKernel K]
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (mf : Measurable f) (mg : Measurable g) (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x)
    {S : Set Ξ} (hS : MeasurableSet S) :
    |(K ∘ₘ reweight μ f).real S - (K ∘ₘ reweight μ g).real S| ≤ ∫ w, |f w-g w| ∂μ := by
  rw [kernel_weighted_real μ K f hf mf nf hS,kernel_weighted_real μ K g hg mg ng hS]
  let q (x : Ω) := (K x).real S
  have mq : Measurable q := (K.measurable_coe hS).ennreal_toReal
  have qb (x : Ω) : |q x| ≤ 1 := by
    change |(K x S).toReal| ≤ 1
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
    rw [ENNReal.ofReal_one, ← measure_univ (μ := K x)]
    exact measure_mono (subset_univ S)
  have hb := ae_of_all μ (fun x => by simpa only [Real.norm_eq_abs] using qb x)
  rw [← integral_sub (hf.mul_bdd mq.aestronglyMeasurable hb) (hg.mul_bdd mq.aestronglyMeasurable hb)]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono ((hf.mul_bdd mq.aestronglyMeasurable hb).sub
    (hg.mul_bdd mq.aestronglyMeasurable hb)).norm (hf.sub hg).abs
  intro x
  simp only [Pi.sub_apply,Real.norm_eq_abs,← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (qb x)

theorem weight_L1 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x) {S : Set Ω} (hS : MeasurableSet S) :
    |(reweight μ f).real S - (reweight μ g).real S| ≤ ∫ w, |f w-g w| ∂μ := by
  rw [reweight_real μ f hf nf S hS,reweight_real μ g hg ng S hS,
    ← integral_sub hf.integrableOn hg.integrableOn]
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (by
    simp only [Real.norm_eq_abs]
    exact setIntegral_le_integral (hf.sub hg).abs (ae_of_all _ fun _ => abs_nonneg _))


open RareFiniteCharacteristicGrid

def comparison {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (K : Kernel Ω Ξ) (L : Kernel Ξ Ω) (P : Measure Ω) (Q : Measure Ξ) (ε : ℝ) : Prop :=
  (∀ S : Set Ξ, MeasurableSet S → |Q.real S - (K ∘ₘ P).real S| ≤ ε) ∧
  (∀ S : Set Ω, MeasurableSet S → |P.real S - (L ∘ₘ Q).real S| ≤ ε)

theorem compact_of_finite_and_L1
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : ∀ n, Measure (Ω n)) (ν : Measure Ξ)
    (P : Set ℝ) (hP : IsCompact P) (f : ∀ n, ℝ → Ω n → ℝ) (g : ℝ → Ξ → ℝ)
    (mf : ∀ n a, a ∈ P → Measurable (f n a)) (mg : ∀ a, a ∈ P → Measurable (g a))
    (hf : ∀ n a, a ∈ P → Integrable (f n a) (μ n)) (hg : ∀ a, a ∈ P → Integrable (g a) ν)
    (nf : ∀ n a, a ∈ P → ∀ x, 0 ≤ f n a x) (ng : ∀ a, a ∈ P → ∀ x, 0 ≤ g a x)
    (hfinite : ∀ (k : ℕ) (a : Fin k → ℝ), (∀ i, a i ∈ P) → ∀ ε > 0,
      ∀ᶠ n in atTop, ∃ K : Kernel (Ω n) Ξ, ∃ L : Kernel Ξ (Ω n),
        IsMarkovKernel K ∧ IsMarkovKernel L ∧ ∀ i,
        comparison K L (reweight (μ n) (f n (a i))) (reweight ν (g (a i))) ε)
    (hmod : ∀ ε > 0, ∃ δ > 0,
      (∀ᶠ n in atTop, ∀ a ∈ P, ∀ b ∈ P, |a-b| < δ →
        (∫ x, |f n a x-f n b x| ∂(μ n)) ≤ ε) ∧
      (∀ a ∈ P, ∀ b ∈ P, |a-b| < δ → (∫ x, |g a x-g b x| ∂ν) ≤ ε)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∃ K : Kernel (Ω n) Ξ, ∃ L : Kernel Ξ (Ω n),
        IsMarkovKernel K ∧ IsMarkovKernel L ∧ ∀ a ∈ P,
        comparison K L (reweight (μ n) (f n a)) (reweight ν (g a)) ε := by
  classical
  intro ε hε
  obtain ⟨δ,hδ,hμ,hν⟩ := hmod (ε/3) (by positivity)
  obtain ⟨net,hnet,hfin,hcover⟩ := hP.finite_cover_balls hδ
  let : Fintype net := hfin.fintype
  let e := Fintype.equivFin net
  let a (i : Fin (Fintype.card net)) := (e.symm i : ℝ)
  have ha (i : Fin (Fintype.card net)) : a i ∈ P := hnet (e.symm i).property
  filter_upwards [hμ,hfinite _ a ha (ε/3) (by positivity)] with n hn hfine
  obtain ⟨K,L,hK,hL,hsmall⟩ := hfine
  let : IsMarkovKernel K := hK
  let : IsMarkovKernel L := hL
  refine ⟨K,L,hK,hL,?_⟩
  intro x hx
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hcover hx)
  let j := e ⟨y,hy⟩
  have hj : a j=y := congrArg Subtype.val (e.symm_apply_apply ⟨y,hy⟩)
  have hd : |x-a j| < δ := by simpa only [Metric.mem_ball,Real.dist_eq,hj] using hy'
  have hm := hn x hx (a j) (ha j) hd
  have hv := hν x hx (a j) (ha j) hd
  have hb := hsmall j
  constructor
  · intro S hS
    let p := (reweight ν (g x)).real S
    let p' := (reweight ν (g (a j))).real S
    let q := (K ∘ₘ reweight (μ n) (f n x)).real S
    let q' := (K ∘ₘ reweight (μ n) (f n (a j))).real S
    change |p-q| ≤ ε
    have e1 : |p-p'| ≤ ε/3 := (weight_L1 ν _ _ (hg x hx) (hg _ (ha j))
      (ng x hx) (ng _ (ha j)) hS).trans hv
    have e2 : |p'-q'| ≤ ε/3 := hb.1 S hS
    have e3 : |q'-q| ≤ ε/3 := by
      rw [abs_sub_comm]
      exact (kernel_L1 (μ n) K _ _ (hf n x hx) (hf n _ (ha j))
        (mf n x hx) (mf n _ (ha j)) (nf n x hx) (nf n _ (ha j)) hS).trans hm
    linarith [abs_sub_le p p' q, abs_sub_le p' q' q]
  · intro S hS
    let p := (reweight (μ n) (f n x)).real S
    let p' := (reweight (μ n) (f n (a j))).real S
    let q := (L ∘ₘ reweight ν (g x)).real S
    let q' := (L ∘ₘ reweight ν (g (a j))).real S
    change |p-q| ≤ ε
    have e1 : |p-p'| ≤ ε/3 := (weight_L1 (μ n) _ _ (hf n x hx) (hf n _ (ha j))
      (nf n x hx) (nf n _ (ha j)) hS).trans hm
    have e2 : |p'-q'| ≤ ε/3 := hb.2 S hS
    have e3 : |q'-q| ≤ ε/3 := by
      rw [abs_sub_comm]
      exact (kernel_L1 ν L _ _ (hg x hx) (hg _ (ha j))
        (mg x hx) (mg _ (ha j)) (ng x hx) (ng _ (ha j)) hS).trans hv
    linarith [abs_sub_le p p' q, abs_sub_le p' q' q]


open RareVisibleCompactBridge

noncomputable def logGrid {k : ℕ} {T : Type*} (r : Fin k → T → ℝ) (x : T) : Grid k :=
  WithLp.toLp 2 (fun i => r i x)

theorem measurable_logGrid {k : ℕ} {T : Type*} [MeasurableSpace T]
    (r : Fin k → T → ℝ) (mr : ∀ i, Measurable (r i)) : Measurable (logGrid r) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable.comp (Measurable.of_eval mr)

theorem grid_log_tests {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ξ : Type*}
    [MeasurableSpace Ξ] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] {k : ℕ}
    (U : ∀ n, Ω n → Grid k) (V : Ξ → Grid k)
    (mU : ∀ n, Measurable (U n)) (mV : Measurable V)
    (h : ∀ t : Grid k, Tendsto (fun n => charFun ((μ n).map (U n)) t) atTop
      (𝓝 (charFun (ν.map V) t))) (q : Grid k → ℝ) (hq : Continuous q)
    (hb : ∃ B, ∀ x, |q x| ≤ B) :
    Tendsto (fun n => ∫ x, q (U n x) ∂(μ n)) atTop (𝓝 (∫ x, q (V x) ∂ν)) := by
  obtain ⟨B,hB⟩ := hb
  have H := TendstoInDistribution.of_tendsto_charFun (fun n => (mU n).aemeasurable)
    mV.aemeasurable h
  let f : BoundedContinuousFunction (Grid k) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup q hq B (fun x => by simpa [Real.norm_eq_abs] using hB x)
  have HH := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp H.tendsto) f
  have h₁ (n : ℕ) : (∫ x, f x ∂((μ n).map (U n))) = ∫ x, q (U n x) ∂(μ n) :=
    integral_map (mU n).aemeasurable f.continuous.measurable.aestronglyMeasurable
  have h₂ : (∫ x, f x ∂(ν.map V)) = ∫ x, q (V x) ∂ν :=
    integral_map mV.aemeasurable f.continuous.measurable.aestronglyMeasurable
  simpa only [ProbabilityMeasure.coe_mk,h₁,h₂] using HH

/-- For the *actual linearized observation-product density*, fixed-grid
characteristic limits determine the entire compact normalized parameter family
in both directions. Limit alternatives are taken on their common null space. -/
theorem visible_product_compact
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ξ : Type*} [MeasurableSpace Ξ]
    (N : ℕ → ℕ) (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (z : ∀ n, Ω n → ℝ)
    (g : ℝ → Ξ → ℝ) (mg : ∀ a ∈ Icc (0:ℝ) 1, Measurable (g a))
    (ig : ∀ a ∈ Icc (0:ℝ) 1, Integrable (fun w => Real.exp (g a w)) ν)
    (g1 : ∀ a ∈ Icc (0:ℝ) 1, (∫ w, Real.exp (g a w) ∂ν) = 1)
    (mz : ∀ n, Measurable (z n)) (iz : ∀ n, Integrable (z n) (μ n))
    (bz : ∀ n w, -(1/2 : ℝ) ≤ z n w) (cz : ∀ n, ∫ w, z n w ∂(μ n) = 0)
    (hchar : ∀ (k : ℕ) (a : Fin k → ℝ), (∀ i, a i ∈ Icc (0:ℝ) 1) → ∀ t : Grid k,
      Tendsto (fun n => charFun ((null N μ n).map
        (logGrid (fun i w => Real.log (density N z n (a i) w)))) t) atTop
      (𝓝 (charFun (ν.map (logGrid (fun i => g (a i)))) t))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∃ K : Kernel (Fin (N n) → Ω n) Ξ, ∃ L : Kernel Ξ (Fin (N n) → Ω n),
      IsMarkovKernel K ∧ IsMarkovKernel L ∧ ∀ a ∈ Icc (0:ℝ) 1,
      comparison K L (reweight (null N μ n) (density N z n a))
        (reweight ν (fun w => Real.exp (g a w))) ε := by
  let P := Icc (0:ℝ) 1
  let f (n : ℕ) (a : ℝ) := density N z n a
  let G (a : ℝ) (w : Ξ) := Real.exp (g a w)
  have mF (n a) : Measurable (f n a) := density_measurable N z n a (mz n)
  have iF (n a) : Integrable (f n a) (null N μ n) := density_integrable N μ z n a (iz n)
  have f1 (n a) : ∫ w, f n a w ∂(null N μ n) = 1 := density_unit N μ z n a (iz n) (cz n)
  have pF (n a) (ha : a ∈ P) (w) : 0 < f n a w := density_positive N z n ha.1 ha.2 (bz n) w
  have ef (n a) (ha : a ∈ P) (w) : Real.exp (Real.log (f n a w)) = f n a w :=
    Real.exp_log (pF n a ha w)
  apply compact_of_finite_and_L1 (null N μ) ν P isCompact_Icc f G
    (fun n a _ => mF n a) (fun a ha => (mg a ha).exp) (fun n a _ => iF n a) ig
    (fun n a ha w => (pF n a ha w).le) (fun _ _ _ => (Real.exp_pos _).le)
  · intro k a ha ε hε
    have hU := fun n => measurable_logGrid (fun i w => Real.log (f n (a i) w))
      (fun i => (mF n (a i)).log)
    have hV := measurable_logGrid (fun i : Fin k => g (a i)) (fun i => mg (a i) (ha i))
    have e1 (n) (i : Fin k) (w) : toLikelihood (logGrid (fun j w => Real.log (f n (a j) w)) w) i =
        f n (a i) w := ef n (a i) (ha i) w
    have e2 (i : Fin k) (w) : toLikelihood (logGrid (fun j => g (a j)) w) i = G (a i) w := rfl
    have HH := RareGridMain.finite_grid_comparison (null N μ) ν _ _ hU hV (hchar k a ha)
      (fun n i => by simpa only [e1] using iF n (a i))
      (fun i => by simpa only [e2] using ig (a i) (ha i))
      (fun n i => by simpa only [e1] using f1 n (a i))
      (fun i => by simpa only [e2] using g1 (a i) (ha i)) ε hε
    simpa only [comparison,e1,e2] using HH
  · have hlog1 (q : ℝ → ℝ) (hq : Continuous q) (hb : ∃ B, ∀ x, |q x| ≤ B) :
        Tendsto (fun n => ∫ w, q (Real.log (f n 1 w)) ∂null N μ n) atTop
        (𝓝 (∫ w, q (g 1 w) ∂ν)) := by
      let a : Fin 1 → ℝ := fun _ => 1
      have ha (i : Fin 1) : a i ∈ P := by simp [a,P]
      let Q (x : Grid 1) := q (x.ofLp 0)
      have hQ : Continuous Q := hq.comp ((continuous_apply 0).comp (PiLp.continuous_ofLp _ _))
      exact grid_log_tests (null N μ) ν _ _ (fun n => measurable_logGrid
        (fun i w => Real.log (f n (a i) w)) (fun i => (mF n (a i)).log))
        (measurable_logGrid (fun i => g (a i)) (fun i => mg (a i) (ha i))) (hchar 1 a ha)
        Q hQ (hb.imp fun _ hB x => hB (x.ofLp 0))
    have hlog2 (x y : ℝ) (hx : x ∈ P) (hy : y ∈ P)
        (q : ℝ × ℝ → ℝ) (hq : Continuous q) (hb : ∃ B, ∀ x, |q x| ≤ B) :
        Tendsto (fun n => ∫ w, q (Real.log (f n x w),Real.log (f n y w)) ∂null N μ n)
          atTop (𝓝 (∫ w, q (g x w,g y w) ∂ν)) := by
      let a (i : Fin 2) := if i=0 then x else y
      have ha (i : Fin 2) : a i ∈ P := by unfold a; split <;> assumption
      let Q (z : Grid 2) := q (z.ofLp 0,z.ofLp 1)
      have hQ : Continuous Q := hq.comp (((continuous_apply 0).comp (PiLp.continuous_ofLp _ _)).prodMk
        ((continuous_apply 1).comp (PiLp.continuous_ofLp _ _)))
      have H := grid_log_tests (null N μ) ν _ _ (fun n => measurable_logGrid
        (fun i w => Real.log (f n (a i) w)) (fun i => (mF n (a i)).log))
        (measurable_logGrid (fun i => g (a i)) (fun i => mg (a i) (ha i))) (hchar 2 a ha)
        Q hQ (hb.imp fun _ hB z => hB (z.ofLp 0,z.ofLp 1))
      have a0 : a 0 = x := by simp [a]
      have a1 : a 1 = y := by simp [a]
      change Tendsto (fun n => ∫ w, q (Real.log (f n (a 0) w),Real.log (f n (a 1) w)) ∂null N μ n)
        atTop (𝓝 (∫ w, q (g (a 0) w,g (a 1) w) ∂ν)) at H
      simpa only [a0,a1] using H
    obtain ⟨c,_,hμ⟩ := visible_L1_modulus N μ z ν (g 1)
      (mg 1 (by simp)) mz iz bz cz hlog1
    let D (t : ℝ) := 2*Real.sqrt (-4*Real.log c*t)
    have hD : Continuous D := continuous_const.mul ((continuous_const.mul continuous_id).sqrt)
    have hd0 : D 0 = 0 := by simp [D]
    have hDlim : Tendsto D (𝓝 0) (𝓝 0) := by
      have H : Tendsto D (𝓝 0) (𝓝 (D 0)) := hD.continuousAt
      rwa [hd0] at H
    intro ε hε
    obtain ⟨δ,hδ,hDδ⟩ := Metric.eventually_nhds_iff.mp ((Metric.tendsto_nhds.mp hDlim) ε hε)
    have localBound (x y : ℝ) (hxy : |x-y| < δ) : D |y-x| ≤ ε := by
      have ht : dist |y-x| 0 < δ := by
        simpa only [Real.dist_eq,sub_zero,abs_abs,abs_sub_comm y x] using hxy
      have := hDδ ht
      exact (le_abs_self _).trans (by simpa only [Real.dist_eq,sub_zero] using this.le)
    refine ⟨δ,hδ,?_,?_⟩
    · filter_upwards [hμ] with n hn
      intro x hx y hy hxy
      exact (hn x hx y hy).trans (localBound x y hxy)
    · intro x hx y hy hxy
      apply (visible_limit_L1_modulus N μ z ν (g x) (g y) (mg x hx) (mg y hy)
        ((ig x hx).sub (ig y hy)).abs mz iz bz hx hy (hlog2 x y hx hy)
        (hμ.mono (fun n hn => hn x hx y hy))).trans
      exact localBound x y hxy


end RareCompactExperiment
