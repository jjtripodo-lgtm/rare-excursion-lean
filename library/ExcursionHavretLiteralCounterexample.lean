module

public import ExcursionAllRoots
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace ExcursionHavret
noncomputable section

def tail (k x : ℝ) : ℝ := x^(-1-k) * (Real.log x)^(-2:ℝ)
def D (k : ℝ) := ∫ x in Ioi (Real.exp 1), tail k x
def unnormalized (k : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (Real.exp 1))).withDensity (fun x => ENNReal.ofReal (tail k x))
def weight (k : ℝ) : ℝ := (1-(1/2:ℝ)^k)/((D k)⁻¹-(1/2:ℝ)^k)
def law (k : ℝ) : Measure ℝ :=
  ENNReal.ofReal (weight k / D k) • unnormalized k +
  ENNReal.ofReal (1-weight k) • Measure.dirac (1/2:ℝ)

theorem tail_measurable (k : ℝ) : Measurable (tail k) := by unfold tail; fun_prop

theorem support_pos {x : ℝ} (hx : x ∈ Ioi (Real.exp 1)) : 0<x :=
  (Real.exp_pos _).trans hx

theorem tail_pos (k : ℝ) {x : ℝ} (hx : x ∈ Ioi (Real.exp 1)) : 0 < tail k x := by
  have hx0 := support_pos hx
  have hl : 0 < Real.log x := by
    have ht := Real.strictMonoOn_log (show Real.exp 1 ∈ Ioi (0:ℝ) from Real.exp_pos _) hx0 hx
    rw [Real.log_exp] at ht
    linarith
  exact mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos hl _)

theorem exp_tilt_moment (k : ℝ) (x : ℝ) :
    Real.exp x * (tail k (Real.exp x) * (Real.exp x)^k) = x^(-2:ℝ) := by
  unfold tail
  rw [Real.log_exp]
  conv_lhs => arg 1; rw [← Real.rpow_one (Real.exp x)]
  calc
    _ = (((Real.exp x)^(1:ℝ)*(Real.exp x)^(-1-k))*(Real.exp x)^k)*x^(-2:ℝ) := by ring
    _ = _ := by
      rw [← Real.rpow_add (Real.exp_pos x),← Real.rpow_add (Real.exp_pos x),
        show (1+(-1-k)+k)=0 by ring,Real.rpow_zero,one_mul]

theorem unnormalized_root_integral (k : ℝ) :
    (∫ x in Ioi (Real.exp 1), tail k x * x^k) = 1 := by
  rw [← integral_comp_exp_Ioi]
  simp_rw [smul_eq_mul,exp_tilt_moment]
  rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

theorem unnormalized_root_integrable (k : ℝ) :
    IntegrableOn (fun x => tail k x * x^k) (Ioi (Real.exp 1)) := by
  apply (integrableOn_comp_exp_Ioi _ _).mp
  simpa only [smul_eq_mul,exp_tilt_moment] using
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) zero_lt_one)

theorem integrable_tail {k : ℝ} (hk : 0<k) :
    IntegrableOn (tail k) (Ioi (Real.exp 1)) := by
  apply (unnormalized_root_integrable k).mono'
    (tail_measurable k).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := Real.exp 1))] with x hx
  have hx1 : 1 < x := (by simp : 1 < Real.exp 1).trans hx
  rw [Real.norm_of_nonneg (tail_pos k hx).le]
  exact le_mul_of_one_le_right (tail_pos k hx).le (Real.one_le_rpow hx1.le hk.le)

theorem tail_log_not_integrable (k : ℝ) :
    ¬ IntegrableOn (fun x => tail k x * (x^k*Real.log x)) (Ioi (Real.exp 1)) := by
  intro h
  have h1 := (integrableOn_comp_exp_Ioi _ _).mpr h
  have h2 : IntegrableOn (fun x : ℝ => x^(-1:ℝ)) (Ioi (1:ℝ)) := by
    apply h1.congr_fun _ measurableSet_Ioi
    intro x hx
    have hx0 : 0<x := zero_lt_one.trans hx
    simp only [smul_eq_mul]
    rw [show Real.exp x * (tail k (Real.exp x) * ((Real.exp x)^k*Real.log (Real.exp x))) =
        (Real.exp x * (tail k (Real.exp x) * (Real.exp x)^k))*Real.log (Real.exp x) by ring,
      exp_tilt_moment,Real.log_exp]
    nth_rw 2 [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]
    congr 1
    norm_num
  exact (not_integrableOn_Ioi_rpow_of_neg_one_le (s := (-1:ℝ)) (a := 1) le_rfl) h2

theorem tail_mass_pos {k : ℝ} (hk : 0<k) : 0 < D k := by
  have hi := integrable_tail hk
  unfold D
  rw [integral_pos_iff_support_of_nonneg_ae _ hi]
  · have E : Ioi (Real.exp 1) ⊆ Function.support (tail k) :=
      fun _ hx => (tail_pos k hx).ne'
    apply lt_of_lt_of_le _ (measure_mono E)
    rw [Measure.restrict_apply_self]
    simp
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := Real.exp 1))] with x hx
    exact (tail_pos k hx).le


theorem tail_mass_lt_one {k : ℝ} (hk : 0<k) : D k < 1 := by
  have hi : IntegrableOn (fun x => tail k x * x^k - tail k x) (Ioi (Real.exp 1)) :=
    (unnormalized_root_integrable k).sub (integrable_tail hk)
  have E : ∀ x ∈ Ioi (Real.exp 1), 0 < tail k x * x^k - tail k x := by
    intro x hx
    have hx1 : 1 < x := (by simp : 1 < Real.exp 1).trans hx
    exact sub_pos.mpr (lt_mul_of_one_lt_right (tail_pos k hx) (Real.one_lt_rpow hx1 hk))
  have h : 0 < ∫ x in Ioi (Real.exp 1), (tail k x * x^k - tail k x) := by
    rw [integral_pos_iff_support_of_nonneg_ae _ hi]
    · apply lt_of_lt_of_le _ (measure_mono (show Ioi (Real.exp 1) ⊆ _ from
        fun x hx => (E x hx).ne'))
      rw [Measure.restrict_apply_self]
      simp
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := Real.exp 1))] with x hx
      exact (E x hx).le
  rw [integral_sub (unnormalized_root_integrable k) (integrable_tail hk),
    unnormalized_root_integral k] at h
  exact sub_pos.mp h

theorem weight_mem {k : ℝ} (hk : 0<k) : weight k ∈ Ioo (0:ℝ) 1 := by
  have ha : (1/2:ℝ)^k < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hk
  have hb : 1 < (D k)⁻¹ := (one_lt_inv₀ (tail_mass_pos hk)).mpr (tail_mass_lt_one hk)
  have hc : 0 < (D k)⁻¹ - (1/2:ℝ)^k := by linarith
  unfold weight
  exact ⟨div_pos (by linarith) hc,(div_lt_one hc).mpr (by linarith)⟩

theorem unnormalized_mass {k : ℝ} (hk : 0<k) :
    unnormalized k univ = ENNReal.ofReal (D k) := by
  unfold unnormalized
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_tail hk)]
  · rfl
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := Real.exp 1))] with x hx
    exact (tail_pos k hx).le

theorem law_probability {k : ℝ} (hk : 0<k) : IsProbabilityMeasure (law k) := by
  have hd := tail_mass_pos hk
  have hw := weight_mem hk
  have hw0 : 0 < weight k := hw.1
  have hw1 : weight k < 1 := hw.2
  constructor
  simp only [law, add_apply,smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _),
    mul_one, unnormalized_mass hk]
  rw [← ENNReal.ofReal_mul (div_nonneg hw0.le hd.le), div_mul_cancel₀ _ hd.ne',
    ← ENNReal.ofReal_add hw0.le (sub_nonneg.mpr hw1.le)]
  norm_num

theorem integrable_unnormalized_iff (k : ℝ) {f : ℝ → ℝ} :
    Integrable f (unnormalized k) ↔ IntegrableOn (fun x => tail k x * f x) (Ioi (Real.exp 1)) := by
  unfold unnormalized
  rw [integrable_withDensity_iff_integrable_smul' ((tail_measurable k).ennreal_ofReal)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := Real.exp 1))] with x hx
  rw [ENNReal.toReal_ofReal (tail_pos k hx).le,smul_eq_mul]

theorem integral_unnormalized (k : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂unnormalized k) = ∫ x in Ioi (Real.exp 1), tail k x * f x := by
  unfold unnormalized
  rw [integral_withDensity_eq_integral_toReal_smul ((tail_measurable k).ennreal_ofReal)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := Real.exp 1))] with x hx
  rw [ENNReal.toReal_ofReal (tail_pos k hx).le,smul_eq_mul]

theorem law_root_integrable {k : ℝ} :
    Integrable (fun x : ℝ => x^k) (law k) :=
  ((integrable_unnormalized_iff k).2 (unnormalized_root_integrable k)).smul_measure
    ENNReal.ofReal_ne_top |>.add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

theorem law_root {k : ℝ} (hk : 0<k) :
    (∫ x, x^k ∂law k) = 1 := by
  have hd := tail_mass_pos hk
  have hw := weight_mem hk
  have hw0 : 0 < weight k := hw.1
  have hw1 : weight k < 1 := hw.2
  have hm := (integrable_unnormalized_iff k).2 (unnormalized_root_integrable k)
  unfold law
  rw [integral_add_measure (hm.smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    integral_smul_measure,smul_eq_mul,smul_eq_mul,integral_unnormalized,
    unnormalized_root_integral,integral_dirac,ENNReal.toReal_ofReal (div_nonneg hw0.le hd.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hw1.le),mul_one]
  have hne : (D k)⁻¹ - (1/2:ℝ)^k ≠ 0 := by
    have ha : (1/2:ℝ)^k < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hk
    have hb : 1 < (D k)⁻¹ := (one_lt_inv₀ hd).mpr (tail_mass_lt_one hk)
    linarith
  have he : weight k * ((D k)⁻¹-(1/2:ℝ)^k) = 1-(1/2:ℝ)^k := by
    rw [weight,div_mul_cancel₀ _ hne]
  rw [div_eq_mul_inv]
  linarith

theorem law_root_log_not_integrable {k : ℝ} (hk : 0<k) :
    ¬ Integrable (fun x : ℝ => x^k * Real.log x) (law k) := by
  intro h
  have hw : 0 < weight k := (weight_mem hk).1
  have hh := (integrable_add_measure.mp h).1
  have H := (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (div_pos hw (tail_mass_pos hk)))
    ENNReal.ofReal_ne_top).mp hh
  exact tail_log_not_integrable k ((integrable_unnormalized_iff k).mp H)

theorem ae_unnormalized_support (k : ℝ) :
    ∀ᵐ x ∂unnormalized k, Real.exp 1 < x := by
  exact withDensity_absolutelyContinuous _ _ |>.ae_le
    (ae_restrict_mem measurableSet_Ioi)

theorem ae_law_iff {k : ℝ} (hk : 0<k) {p : ℝ → Prop} :
    (∀ᵐ x ∂law k, p x) ↔ (∀ᵐ x ∂unnormalized k, p x) ∧ p (1/2:ℝ) := by
  have hw0 : 0 < weight k := (weight_mem hk).1
  have hw1 : weight k < 1 := (weight_mem hk).2
  have e (r : ℝ) (hr : 0 < r) (μ : Measure ℝ) :
      (∀ᵐ x ∂ENNReal.ofReal r • μ, p x) ↔ ∀ᵐ x ∂μ, p x := by
    rw [ae_iff,ae_iff,smul_apply,smul_eq_mul,mul_eq_zero,
      or_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hr)]
  rw [law,ae_add_measure_iff,e _ (div_pos hw0 (tail_mass_pos hk)), e _ (sub_pos.mpr hw1),
    ae_dirac_eq, eventually_pure]

theorem law_positive {k : ℝ} (hk : 0<k) : ∀ᵐ x ∂law k, 0<x :=
  (ae_law_iff hk).2 ⟨(ae_unnormalized_support k).mono (fun _ hx => support_pos hx),by norm_num⟩

theorem law_not_one {k : ℝ} (hk : 0<k) : ¬ (∀ᵐ x ∂law k, x = 1) :=
  fun h => (by norm_num : (1/2:ℝ) ≠ 1) ((ae_law_iff hk).1 h).2

theorem law_nonarithmetic {k : ℝ} (hk : 0<k) (c : ℝ) :
    ¬ (∀ᵐ x ∂law k, 0 < x → Real.log x ∈ AddSubgroup.zmultiples c) := by
  intro h
  have hU := ((ae_law_iff hk).1 h).1
  have he : ∀ᵐ x ∂(volume.restrict (Ioi (Real.exp 1))), 0 < x →
      Real.log x ∈ AddSubgroup.zmultiples c := by
    have h' := (ae_withDensity_iff ((tail_measurable k).ennreal_ofReal)).1 hU
    filter_upwards [h',ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := Real.exp 1))] with x h₁ hx
    exact h₁ (ENNReal.ofReal_ne_zero_iff.mpr (tail_pos k hx))
  let S : Set ℝ := Set.range (fun n : ℤ => Real.exp (n • c))
  have Hs : S.Countable := countable_range _
  have hS : (volume.restrict (Ioi (Real.exp 1))) S = 0 := Hs.measure_zero _
  have H : ∀ᵐ x ∂volume.restrict (Ioi (Real.exp 1)), x ∈ S := by
    filter_upwards [he,ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := Real.exp 1))] with x h₁ hx
    have hx0 := support_pos hx
    obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (h₁ hx0)
    exact ⟨n, by change Real.exp (n • c) = x; rw [hn,Real.exp_log hx0]⟩
  have : volume.restrict (Ioi (Real.exp 1)) (univ : Set ℝ) = 0 := by
    rwa [← (measure_congr (ae_eq_univ.mpr H))]
  rw [Measure.restrict_apply_univ] at this
  simp at this

open ProbabilityTheory

def probability (k : ℝ) : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => law k)
def multiplier (i : ℕ) (w : ℕ → ℝ) : ℝ := max (w i) 0

theorem multiplier_measurable (i : ℕ) : Measurable (multiplier i) :=
  (measurable_pi_apply i).max measurable_const

theorem multiplier_map {k : ℝ} (hk : 0<k) (i : ℕ) :
    (probability k).map (multiplier i) = law k := by
  let _ := law_probability hk
  have hp := measurePreserving_eval_infinitePi (fun _ : ℕ => law k) i
  apply Eq.trans (Measure.map_congr (f := multiplier i) (g := fun w : ℕ → ℝ => w i) ?_) hp.map_eq
  filter_upwards [hp.quasiMeasurePreserving.ae (law_positive hk)] with w hw
  exact max_eq_left hw.le

theorem literal_conjecture_example {k : ℝ} (hk : 0<k) :
    (∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ w ∂probability k,
      Tendsto (fun m => ExcursionTerminalCorrection.growth (Real.sqrt t)
        (fun i => multiplier i w) m)
        atTop (𝓝 (ExcursionPhysicalLambda.stationaryRate (probability k) multiplier t))) ∧
    Tendsto (fun t => (ExcursionPhysicalLambda.stationaryRate (probability k) multiplier t -
      ExcursionAllRoots.polynomial (probability k) multiplier k t)/ExcursionAllRoots.scale k t)
      (𝓝[>] 0) (𝓝 0) := by
  let _ := law_probability hk
  have hi : iIndepFun multiplier (probability k) :=
    iIndepFun_infinitePi (X := fun _ => fun x : ℝ => max x 0)
      (fun _ => measurable_id.max measurable_const)
  have hp (f : ℝ → ℝ) (hf : Measurable f) :
      Integrable (f ∘ multiplier 0) (probability k) ↔ Integrable f (law k) := by
    rw [← multiplier_map hk 0]
    exact (integrable_map_measure hf.aestronglyMeasurable (multiplier_measurable 0).aemeasurable).symm
  have hai : Integrable (fun w => (multiplier 0 w)^k) (probability k) :=
    (hp _ (by fun_prop)).2 law_root_integrable
  have har : (∫ w, (multiplier 0 w)^k ∂probability k) = 1 := by
    rw [← law_root hk,← multiplier_map hk 0,
      integral_map (multiplier_measurable 0).aemeasurable (by fun_prop)]
  have hl : ¬ Integrable (ExcursionAllRoots.logTilt multiplier k) (probability k) := by
    exact fun h => law_root_log_not_integrable hk ((hp (fun x => x^k * Real.log x) (by fun_prop)).1 h)
  have hn : ¬ (multiplier 0 =ᵐ[probability k] fun _ => (1:ℝ)) := by
    intro h
    apply law_not_one hk
    rw [← multiplier_map hk 0, ae_map_iff (multiplier_measurable 0).aemeasurable]
    · exact h
    · exact measurableSet_singleton _
  have hna (c : ℝ) (_ : 0<c) :
      ¬ (∀ᵐ w ∂probability k, 0 < multiplier 0 w →
        Real.log (multiplier 0 w) ∈ AddSubgroup.zmultiples c) := by
    intro h
    apply law_nonarithmetic hk c
    rw [← multiplier_map hk 0, ae_map_iff (multiplier_measurable 0).aemeasurable]
    · exact h
    · have C : (↑(AddSubgroup.zmultiples c) : Set ℝ).Countable := by
        have he : (↑(AddSubgroup.zmultiples c) : Set ℝ) = range (fun i : ℤ => i • c) := by
          ext x; exact AddSubgroup.mem_zmultiples_iff
        rw [he]; exact countable_range _
      convert (measurableSet_Ioi (a := (0:ℝ))).compl.union (Real.measurable_log C.measurableSet) using 1
      ext x
      simp [imp_iff_not_or, not_lt]
  let _ : IsProbabilityMeasure (probability k) := by unfold probability; infer_instance
  obtain ⟨hGrow,hL,_⟩ := ExcursionAllRoots.actual_all_positive_roots (probability k) multiplier
    multiplier_measurable (fun _ _ => le_max_right _ _) hi
    (fun i => (multiplier_map hk i).trans (multiplier_map hk 0).symm) hn hk hai har hna
  exact ⟨hGrow, by simpa only [ExcursionAllRoots.coefficient,ite_eq_right hl] using hL⟩

theorem tendsto_sq_right_zero :
    Tendsto (fun e : ℝ => e^2) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_,?_⟩
  · simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using
      ((show Continuous (fun x : ℝ => x^2) by fun_prop).continuousAt (x := (0:ℝ))).tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · filter_upwards [(show ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e from self_mem_nhdsWithin)] with e he
    exact show 0 < e^2 from pow_pos he _

theorem half_root_degree : ExcursionAllRoots.degree (1/2:ℝ) = 0 := by
  unfold ExcursionAllRoots.degree
  have hc : ⌈(1/2:ℝ)⌉₊ = 1 := (Nat.ceil_eq_iff (by omega : 1 ≠ 0)).2 (by norm_num)
  rw [hc]

theorem half_root_noninteger : ¬ExcursionAllRoots.integerRoot (1/2:ℝ) := by
  unfold ExcursionAllRoots.integerRoot
  rw [half_root_degree]
  norm_num

def havretRate (k e : ℝ) : ℝ :=
  ExcursionPhysicalLambda.stationaryRate (probability k) multiplier (e^2)

/-- This instance of Havret (1.3) has an empty regular polynomial and a
predicted strictly positive ratio to ε. The actual ratio tends to zero. -/
theorem havret_half_root_actual :
    (∀ e ∈ Ioc (0:ℝ) 1, ∀ᵐ w ∂probability (1/2:ℝ),
      Tendsto (fun m => ExcursionTerminalCorrection.growth e (fun i => multiplier i w) m)
        atTop (𝓝 (havretRate (1/2) e))) ∧
    Tendsto (fun e => havretRate (1/2) e/e) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hm,hL⟩ := literal_conjecture_example (by norm_num : (0:ℝ)<1/2)
  refine ⟨?_,?_⟩
  · intro e he
    have hs : e^2 ∈ Ioc (0:ℝ) 1 := ⟨pow_pos he.1 _,pow_le_one₀ he.1.le he.2⟩
    simpa only [Real.sqrt_sq he.1.le,havretRate] using hm (e^2) hs
  · refine (hL.comp tendsto_sq_right_zero).congr' ?_
    filter_upwards [(show ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e from self_mem_nhdsWithin)] with e he
    simp only [Function.comp_apply,ExcursionAllRoots.polynomial,half_root_degree,Finset.range_zero,
      Finset.sum_empty,sub_zero,ExcursionAllRoots.scale,ite_eq_right half_root_noninteger,havretRate,
      ← Real.sqrt_eq_rpow,Real.sqrt_sq he.le]

theorem havret_conjecture_1_3_fails :
    ¬ ∃ C : ℝ, 0<C ∧ Tendsto (fun e => havretRate (1/2) e/e) (𝓝[>] 0) (𝓝 C) := by
  rintro ⟨C,hC,h⟩
  exact hC.ne' (tendsto_nhds_unique h havret_half_root_actual.2)

end
end ExcursionHavret
