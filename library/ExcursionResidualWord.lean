module

public import ExcursionResidualCritical
public import ExcursionAnalyticB
public import ExcursionTerminalCorrection

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace ExcursionResidualWord
noncomputable section
open RareExcursionComposition ExcursionUniformRemainder ExcursionPhysicalCorrector ExcursionTaylorBridge

/-- Independence between a fresh step and an arbitrary measurable statistic of
the preceding finite word. -/
theorem fresh_indep_prefix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Ω → ℝ)
    (mA : ∀ i, Measurable (A i)) (hA : iIndepFun A μ) (d : ℕ)
    (f : (Fin d → ℝ) → ℝ) (mf : Measurable f) :
    IndepFun (A d) (fun x => f (fun i : Fin d => A i x)) μ := by
  let L : Set ℕ := {d}
  let R : Set ℕ := Iio d
  have hD : Disjoint L R := by simp [L,R,Set.disjoint_singleton_left]
  let g : (L → ℝ) → ℝ := fun a => a ⟨d,by simp [L]⟩
  let k : (R → ℝ) → ℝ := fun a => f (fun i : Fin d => a ⟨i.val,i.isLt⟩)
  have hg : Measurable g := measurable_pi_apply _
  have hk : Measurable k := mf.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  exact (iIndepFun.indepFun_set L R hD hA mA).comp hg hk

def pref (d : ℕ) (w : Fin d → ℝ) : ℕ → ℝ := fun j => if h : j < d then w ⟨j,h⟩ else 0

theorem measurable_iter_prefix (d : ℕ) (y : ℝ) :
    Measurable (fun w : Fin d → ℝ => iter (pref d w) y d) := by
  have h (n : ℕ) : Measurable (fun w : Fin d → ℝ => iter (pref d w) y n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have hA : Measurable (fun w : Fin d → ℝ => pref d w n) := by
        by_cases hn : n < d
        · simpa [pref,hn] using (measurable_pi_apply (⟨n,hn⟩ : Fin d))
        · simp [pref,hn]
      exact (hA.mul ih).div (measurable_const.add ih)
  exact h d

theorem iter_prefix_eq (A : ℕ → ℝ) (y : ℝ) (d : ℕ) :
    iter (pref d (fun i : Fin d => A i.val)) y d = iter A y d := by
  have h (j : ℕ) (hj : j ≤ d) :
      iter (pref d (fun i : Fin d => A i.val)) y j = iter A y j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iter,iter,ih (by omega), pref, dite_eq_left (show j < d by omega)]
  exact h d le_rfl

/-- Fresh multiplication gives the exact expected difference of monomial
evaluations under one further Möbius step. -/
theorem expected_power_step {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (mA : ∀ i, Measurable (A i)) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (d j : ℕ) (y : ℝ) :
    (∫ x, (iter (fun i => A i x) y (d+1))^j ∂μ) =
      (∫ x, (A 0 x)^j ∂μ) *
        (∫ x, (iter (fun i => A i x) y d/(1+iter (fun i => A i x) y d))^j ∂μ) := by
  let w : Ω → ℝ := fun x => iter (fun i => A i x) y d / (1+iter (fun i => A i x) y d)
  have mf := measurable_iter_prefix d y
  let f : (Fin d → ℝ) → ℝ := fun a => iter (pref d a) y d/(1+iter (pref d a) y d)
  have mF : Measurable f := mf.div (measurable_const.add mf)
  have hwe : (fun x => f (fun i : Fin d => A i x)) = w := by
    ext x
    dsimp only [f,w]
    rw [iter_prefix_eq (fun i => A i x) y d]
  have hInd := fresh_indep_prefix μ A mA hi d f mF
  rw [hwe] at hInd
  have mw : Measurable w := hwe ▸ mF.comp (Measurable.of_eval fun i => mA i)
  have mpg : Measurable (fun x : ℝ => x^j) := measurable_id.pow_const _
  have h := (hInd.comp mpg mpg).integral_mul_eq_mul_integral
    (mpg.comp (mA d)).aestronglyMeasurable (mpg.comp mw).aestronglyMeasurable
  have he : (∫ x, (A d x)^j ∂μ) = ∫ x, (A 0 x)^j ∂μ := by
    change (∫ x, (fun v : ℝ => v^j) (A d x) ∂μ) = ∫ x, (fun v : ℝ => v^j) (A 0 x) ∂μ
    rw [← integral_map (mA d).aemeasurable mpg.aestronglyMeasurable,hd,
      integral_map (mA 0).aemeasurable mpg.aestronglyMeasurable]
  change (∫ x, (A d x)^j*(w x)^j ∂μ) = _ at h
  simp only [Function.comp_apply] at h
  rw [he] at h
  simpa only [iter,w,mul_div_assoc,mul_pow] using h

def coeff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (j : Fin n) : ℝ :=
  -analyticCandidate n (moments μ A) 0 j * (-1)^(j.val+1)

theorem actual_expected_word_decomposition {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Ω → ℝ) (mA : ∀ i, Measurable (A i))
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (n d : ℕ) (y : ℝ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A 0 ω)^(j.val+1)) μ)
    (hLog : Integrable (fun x => Real.log (1+iter (fun i => A i x) y d)) μ)
    (hP : ∀ j : Fin n, Integrable (fun x => (iter (fun i => A i x) y d)^(j.val+1)) μ)
    (hU : ∀ j : Fin n, Integrable (fun x =>
      (iter (fun i => A i x) y d/(1+iter (fun i => A i x) y d))^(j.val+1)) μ) :
    (∫ x, R μ (A 0) n 0 (iter (fun i => A i x) y d) ∂μ) =
      (∫ x, Real.log (1+iter (fun i => A i x) y d) ∂μ) +
      ∑ j : Fin n, coeff μ (A 0) n j *
        ((∫ x, (iter (fun i => A i x) y (d+1))^(j.val+1) ∂μ) -
         ∫ x, (iter (fun i => A i x) y d)^(j.val+1) ∂μ) := by
  let V : Ω → ℝ := fun x => iter (fun i => A i x) y d
  let L : Ω → ℝ := fun x => Real.log (1+V x)
  let P (j : Fin n) (x : Ω) := (V x)^(j.val+1)
  let U (j : Fin n) (x : Ω) := (V x/(1+V x))^(j.val+1)
  let C (j : Fin n) := coeff μ (A 0) n j
  let M (j : Fin n) := moments μ (A 0) j.val
  have hF (j : Fin n) : Integrable (fun x => C j*(M j*U j x-P j x)) μ :=
    (((hU j).const_mul (M j)).sub (hP j)).const_mul (C j)
  have hR (x : Ω) : R μ (A 0) n 0 (V x) =
      L x + ∑ j : Fin n, C j*(M j*U j x-P j x) := by
    rw [original_rational_form μ (A 0) n hA,ExcursionAnalyticB.physical_B_zero μ (A 0) n hA]
    simp only [neg_zero,zero_add,sub_zero,L]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [neg_div,neg_eq_neg_one_mul ((V x)/(1+V x)),neg_eq_neg_one_mul (V x),mul_pow,mul_pow]
    dsimp only [C, coeff,M,U,P]
    ring
  change (∫ x, R μ (A 0) n 0 (V x) ∂μ) = (∫ x, L x ∂μ) + _
  simp only [hR]
  rw [integral_add hLog (integrable_finsetSum _ fun j _ => hF j),integral_finsetSum _ fun j _ => hF j]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,integral_sub ((hU j).const_mul (M j)) (hP j),integral_const_mul,
    expected_power_step μ A mA hi hd d (j.val+1) y]
  rfl

end
end ExcursionResidualWord

namespace ExcursionResidualWord
noncomputable section
open RareExcursionComposition ExcursionPhysicalCorrector ExcursionTaylorBridge

theorem measurable_iter {Ω : Type*} [MeasurableSpace Ω] (A : ℕ → Ω → ℝ)
    (mA : ∀ i, Measurable (A i)) (d : ℕ) (y : ℝ) :
    Measurable (fun x => iter (fun i => A i x) y d) := by
  induction d with
  | zero => exact measurable_const
  | succ d ih => exact ((mA d).mul ih).div (measurable_const.add ih)

theorem iter_power_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (mA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    {p y : ℝ} (hp : 0 < p) (hy : 0 ≤ y) (hI : Integrable (fun x => (A 0 x)^p) μ)
    (d : ℕ) :
    Integrable (fun x => (iter (fun i => A i x) y d)^p) μ ∧
    Integrable (fun x => (iter (fun i => A i x) y d/(1+iter (fun i => A i x) y d))^p) μ := by
  let V : Ω → ℝ := fun x => iter (fun i => A i x) y d
  have hg : Measurable (fun z : ℝ => z^p) := measurable_id.pow_const _
  have hAll (i : ℕ) : Integrable (fun x => (A i x)^p) μ := by
    have h := (integrable_map_measure hg.aestronglyMeasurable (mA 0).aemeasurable).mpr hI
    rw [← hd i] at h
    exact (integrable_map_measure hg.aestronglyMeasurable (mA i).aemeasurable).mp h
  have hQ := (ExcursionMovingTail.independent_word_moments μ A p hp mA ha hi hAll d).1
  have mV := measurable_iter A mA d y
  have hVn (x : Ω) : 0 ≤ V x := by
    dsimp only [V]
    rw [iter_formula _ (fun i => ha i x) hy]
    exact div_nonneg (mul_nonneg (prod_nonneg _ (fun i => ha i x) d) hy)
      (den_pos _ (fun i => ha i x) hy d).le
  have hF : Integrable (fun x => (V x)^p) μ := by
    refine (hQ.mul_const (y^p)).mono' (mV.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hVn x) _),← Real.mul_rpow (prod_nonneg _ (fun i => ha i x) d) hy]
    apply Real.rpow_le_rpow (hVn x) _ hp.le
    dsimp only [V]
    rw [iter_formula _ (fun i => ha i x) hy]
    exact div_le_self (mul_nonneg (prod_nonneg _ (fun i => ha i x) d) hy)
      (le_add_of_nonneg_right (mul_nonneg (sum_nonneg _ (fun i => ha i x) d) hy))
  refine ⟨hF,hF.mono' ((mV.div (measurable_const.add mV)).pow_const _).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)⟩
  have hn : 0 ≤ V x/(1+V x) := div_nonneg (hVn x) (add_nonneg zero_le_one (hVn x))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn _)]
  exact Real.rpow_le_rpow hn (div_le_self (hVn x) (le_add_of_nonneg_right (hVn x))) hp.le

/-- The exact expected prefix decomposition under the actual root hypotheses:
no log or ratio integrability remains assumed. -/
theorem actual_expected_word_root {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (mA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (n d : ℕ) {κ y : ℝ} (hlo : (n:ℝ) < κ) (hy : 0 ≤ y)
    (hki : Integrable (fun x => (A 0 x)^κ) μ)
    (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1) :
    (∫ x, R μ (A 0) n 0 (iter (fun i => A i x) y d) ∂μ) =
      (∫ x, Real.log (1+iter (fun i => A i x) y d) ∂μ) +
      ∑ j : Fin n, coeff μ (A 0) n j *
        ((∫ x, (iter (fun i => A i x) y (d+1))^(j.val+1) ∂μ) -
         ∫ x, (iter (fun i => A i x) y d)^(j.val+1) ∂μ) := by
  have hk : 0 < κ := (Nat.cast_nonneg n).trans_lt hlo
  have hI (j : Fin n) : Integrable (fun ω => (A 0 ω)^(j.val+1)) μ := by
    have h := ExcursionStrictMoment.subroot (A 0) (mA 0) (ha 0) hnot
      (p := ((j.val+1:ℕ):ℝ)) (by positivity) (lt_of_le_of_lt (by exact_mod_cast j.isLt) hlo) hki hroot
    simpa only [Real.rpow_natCast] using h.1
  have hP (j : Fin n) := iter_power_integrable μ A mA ha hi hd
    (p := ((j.val+1:ℕ):ℝ)) (by positivity) hy (by simpa only [Real.rpow_natCast] using hI j) d
  have hLog := ExcursionTerminalCorrection.log_integrable_of_power μ
    (fun x => iter (fun i => A i x) y d) (measurable_iter A mA d y)
    (fun x => by
      rw [iter_formula _ (fun i => ha i x) hy]
      exact div_nonneg (mul_nonneg (prod_nonneg _ (fun i => ha i x) d) hy)
        (den_pos _ (fun i => ha i x) hy d).le) hk
    (iter_power_integrable μ A mA ha hi hd hk hy hki d).1
  exact actual_expected_word_decomposition μ A mA hi hd n d y hI hLog
    (fun j => by simpa only [Real.rpow_natCast] using (hP j).1)
    (fun j => by simpa only [Real.rpow_natCast] using (hP j).2)

end
end ExcursionResidualWord
