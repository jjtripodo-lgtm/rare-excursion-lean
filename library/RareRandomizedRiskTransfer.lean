module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal
namespace RareRandomizedRiskTransfer

def Test {X : Type*} [MeasurableSpace X] (f : X → ℝ) : Prop :=
  Measurable f ∧ ∀ x, f x ∈ Icc (0:ℝ) 1

theorem test_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (h : Test f) : Integrable f μ :=
  Integrable.of_bound h.1.aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h.2 x).1]
    exact (h.2 x).2)

theorem compl_test {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (h : Test f) : Test (fun x => 1-f x) :=
  ⟨measurable_const.sub h.1, fun x => ⟨by linarith [(h.2 x).2],by linarith [(h.2 x).1]⟩⟩

theorem layer_unit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (h : Test f) :
    (∫ x, f x ∂μ) = ∫ t in Ioc (0:ℝ) 1, μ.real {x | t < f x} := by
  rw [test_integrable h |>.integral_eq_integral_meas_lt (.of_forall fun x => (h.2 x).1)]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro t ht
  have ht1 : 1 ≤ t := le_of_lt (lt_of_not_ge fun hh => ht.2 ⟨ht.1,hh⟩)
  rw [show {x | t < f x} = ∅ from Set.eq_empty_iff_forall_notMem.2
    (fun x hx => (not_lt_of_ge ((h.2 x).2.trans ht1)) hx)]
  simp

theorem event_to_test {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (he : ∀ s, MeasurableSet s → |μ.real s - ν.real s| ≤ ε)
    {f : X → ℝ} (h : Test f) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ ε := by
  have int (m : Measure X) [IsProbabilityMeasure m] :
      Integrable (fun t : ℝ => m.real {x | t < f x}) (volume.restrict (Ioc 0 1)) := by
    refine Integrable.of_bound ?_ 1 (.of_forall fun t => ?_)
    · exact (Antitone.measurable (fun _ _ hst => (ENNReal.toReal_le_toReal
          (measure_ne_top _ _) (measure_ne_top _ _)).2
          (measure_mono (fun _ hy => lt_of_le_of_lt hst hy)))).aestronglyMeasurable
    · change ‖(m {x | t < f x}).toReal‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using
        (measure_mono (Set.subset_univ {x | t < f x}) : m {x | t < f x} ≤ m univ))
  rw [layer_unit μ h,layer_unit ν h, ← integral_sub (int μ) (int ν), ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t in Ioc (0:ℝ) 1, ‖μ.real {x | t < f x} - ν.real {x | t < f x}‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioc (0:ℝ) 1, ε := by
      apply integral_mono ((int μ).sub (int ν)).norm (integrable_const ε)
      intro t
      exact he _ (measurableSet_lt measurable_const h.1)
    _ = ε := by simp [Real.volume_real_Ioc]

noncomputable def pull {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) (f : Y → ℝ) (x : X) := ∫ y, f y ∂K x

theorem pull_test {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] {f : Y → ℝ} (h : Test f) : Test (pull K f) := by
  refine ⟨(h.1.stronglyMeasurable.integral_kernel (κ := K)).measurable, fun x => ⟨?_,?_⟩⟩
  · exact integral_nonneg (fun y => (h.2 y).1)
  · change (∫ y, f y ∂K x) ≤ 1
    calc
      _ ≤ ∫ _ : Y, (1:ℝ) ∂K x := integral_mono (test_integrable h) (integrable_const _) (fun y => (h.2 y).2)
      _ = _ := by simp

theorem pull_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : Y → ℝ} (h : Test f) :
    (∫ x, pull K f x ∂μ) = ∫ y, f y ∂(K ∘ₘ μ) := by
  have hh := pull_test K h
  have he (x : X) : ENNReal.ofReal (pull K f x) = ∫⁻ y, ENNReal.ofReal (f y) ∂K x :=
    ofReal_integral_eq_lintegral_ofReal (test_integrable h) (.of_forall fun y => (h.2 y).1)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => (hh.2 x).1) hh.1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => (h.2 x).1) h.1.aestronglyMeasurable]
  simp_rw [he]
  rw [Measure.lintegral_bind (Kernel.aemeasurable K) h.1.ennreal_ofReal.aemeasurable]

theorem pull_compl {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] {f : Y → ℝ} (h : Test f) :
    pull K (fun y => 1-f y) = fun x => 1-pull K f x := by
  funext x
  unfold pull
  rw [integral_sub (integrable_const _) (test_integrable h)]
  simp

theorem kernel_test_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] {ε : ℝ}
    (he : ∀ s, MeasurableSet s → |(K ∘ₘ μ).real s - ν.real s| ≤ ε)
    {f : Y → ℝ} (h : Test f) :
    |(∫ x, pull K f x ∂μ) - ∫ y, f y ∂ν| ≤ ε := by
  rw [pull_integral K μ h]
  exact event_to_test _ _ he h


noncomputable def risk {X : Type*} [MeasurableSpace X] (Q P : Measure X) (f : X → ℝ) :=
  (∫ x, f x ∂Q) + ∫ x, (1-f x) ∂P

theorem integral_bounds {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (h : Test f) :
    (∫ x, f x ∂μ) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun x => (h.2 x).1),?_⟩
  calc
    _ ≤ ∫ _ : X, (1:ℝ) ∂μ :=
      integral_mono (test_integrable h) (integrable_const _) (fun x => (h.2 x).2)
    _ = _ := by simp

theorem risk_bounds {X : Type*} [MeasurableSpace X] (Q P : Measure X)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {f : X → ℝ} (h : Test f) :
    risk Q P f ∈ Icc (0:ℝ) 2 := by
  unfold risk
  exact ⟨add_nonneg (integral_bounds Q h).1 (integral_bounds P (compl_test h)).1,
    by linarith [(integral_bounds Q h).2, (integral_bounds P (compl_test h)).2]⟩

theorem kernel_risk_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    (Q P : Measure X) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (Q' P' : Measure Y) [IsProbabilityMeasure Q'] [IsProbabilityMeasure P']
    {ε δ : ℝ}
    (hQ : ∀ s, MeasurableSet s → |(K ∘ₘ Q).real s - Q'.real s| ≤ ε)
    (hP : ∀ s, MeasurableSet s → |(K ∘ₘ P).real s - P'.real s| ≤ δ)
    {f : Y → ℝ} (h : Test f) :
    |risk Q P (pull K f) - risk Q' P' f| ≤ ε+δ := by
  have h1 := kernel_test_bound K Q Q' hQ h
  have h2 := kernel_test_bound K P P' hP (compl_test h)
  rw [pull_compl K h] at h2
  unfold risk
  rw [show (∫ x, pull K f x ∂Q) + (∫ x, 1-pull K f x ∂P) -
      ((∫ y, f y ∂Q') + (∫ y, 1-f y ∂P')) =
      ((∫ x, pull K f x ∂Q) - (∫ y, f y ∂Q')) +
        ((∫ x, 1-pull K f x ∂P) - (∫ y, 1-f y ∂P')) by ring]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

noncomputable def worst {X Θ : Type*} [MeasurableSpace X]
    (Q : Measure X) (P : Θ → Measure X) (f : X → ℝ) :=
  sSup (Set.range fun t => risk Q (P t) f)

noncomputable def value {X Θ : Type*} [MeasurableSpace X]
    (Q : Measure X) (P : Θ → Measure X) :=
  sInf {r | ∃ f : X → ℝ, Test f ∧ worst Q P f = r}

variable {X Y Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Θ]

omit [Nonempty Θ] in
theorem worst_range_bddAbove (Q : Measure X) (P : Θ → Measure X)
    [IsProbabilityMeasure Q] [∀ t, IsProbabilityMeasure (P t)] {f : X → ℝ} (h : Test f) :
    BddAbove (Set.range fun t => risk Q (P t) f) :=
  ⟨2, fun _ ⟨t,ht⟩ => ht ▸ (risk_bounds Q (P t) h).2⟩

theorem worst_nonnegative (Q : Measure X) (P : Θ → Measure X)
    [IsProbabilityMeasure Q] [∀ t, IsProbabilityMeasure (P t)] {f : X → ℝ} (h : Test f) :
    0 ≤ worst Q P f := by
  let t : Θ := Classical.choice inferInstance
  exact (risk_bounds Q (P t) h).1.trans
    (le_csSup (worst_range_bddAbove Q P h) ⟨t,rfl⟩)

theorem value_set_bddBelow (Q : Measure X) (P : Θ → Measure X)
    [IsProbabilityMeasure Q] [∀ t, IsProbabilityMeasure (P t)] :
    BddBelow {r | ∃ f : X → ℝ, Test f ∧ worst Q P f = r} :=
  ⟨0, fun _ ⟨_f,h,hf⟩ => hf ▸ worst_nonnegative Q P h⟩

omit [Nonempty Θ] in
theorem value_set_nonempty (Q : Measure X) (P : Θ → Measure X) :
    {r | ∃ f : X → ℝ, Test f ∧ worst Q P f = r}.Nonempty :=
  ⟨_,⟨fun _ => 0, ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩,rfl⟩⟩

theorem value_le_of_kernel (K : Kernel X Y) [IsMarkovKernel K]
    (Q : Measure X) (P : Θ → Measure X)
    [IsProbabilityMeasure Q] [∀ t, IsProbabilityMeasure (P t)]
    (Q' : Measure Y) (P' : Θ → Measure Y)
    [IsProbabilityMeasure Q'] [∀ t, IsProbabilityMeasure (P' t)]
    {ε δ : ℝ}
    (hQ : ∀ s, MeasurableSet s → |(K ∘ₘ Q).real s - Q'.real s| ≤ ε)
    (hP : ∀ t s, MeasurableSet s → |(K ∘ₘ P t).real s - (P' t).real s| ≤ δ) :
    value Q P ≤ value Q' P' + (ε+δ) := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (value_set_nonempty Q' P')
  intro r hr
  obtain ⟨f,hf,rfl⟩ := hr
  rw [sub_le_iff_le_add]
  have hk := pull_test K hf
  refine (csInf_le (value_set_bddBelow Q P) (show worst Q P (pull K f) ∈ _ from ⟨_,hk,rfl⟩)).trans ?_
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨t,rfl⟩
  have b := (abs_le.mp (kernel_risk_bound K Q (P t) Q' (P' t) hQ (hP t) hf)).2
  have b' : risk Q' (P' t) f ≤ worst Q' P' f := le_csSup (worst_range_bddAbove Q' P' hf) ⟨t,rfl⟩
  linarith

theorem value_abs_le_of_kernels (K : Kernel X Y) [IsMarkovKernel K]
    (J : Kernel Y X) [IsMarkovKernel J]
    (Q : Measure X) (P : Θ → Measure X)
    [IsProbabilityMeasure Q] [∀ t, IsProbabilityMeasure (P t)]
    (Q' : Measure Y) (P' : Θ → Measure Y)
    [IsProbabilityMeasure Q'] [∀ t, IsProbabilityMeasure (P' t)]
    {ε δ : ℝ}
    (hQ : ∀ s, MeasurableSet s → |(K ∘ₘ Q).real s - Q'.real s| ≤ ε)
    (hP : ∀ t s, MeasurableSet s → |(K ∘ₘ P t).real s - (P' t).real s| ≤ δ)
    (hQ' : ∀ s, MeasurableSet s → |(J ∘ₘ Q').real s - Q.real s| ≤ ε)
    (hP' : ∀ t s, MeasurableSet s → |(J ∘ₘ P' t).real s - (P t).real s| ≤ δ) :
    |value Q P - value Q' P'| ≤ ε+δ := by
  have h₁ := value_le_of_kernel K Q P Q' P' hQ hP
  have h₂ := value_le_of_kernel J Q' P' Q P hQ' hP'
  rw [abs_le]
  constructor <;> linarith

end RareRandomizedRiskTransfer
