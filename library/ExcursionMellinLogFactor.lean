module

public import ExcursionBetaIntegrable
public import ExcursionMellinChange
public import ExcursionSecondMellinFactor
public import ExcursionLogScalingTonelli
public import RareExcursionComposition

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace ExcursionMellinLogFactor
open ExcursionLogRemainderFTC ExcursionPerpetuityAtRoot

theorem log_global_power (m : ℕ) {k : ℝ} (hk : 0 < k)
    (hlo : (m:ℝ) < k) (hhi : k < (m:ℝ)+1) :
    ∃ C ≥ 0, ∀ y ≥ 0, |remainder m y| ≤ C*y^k := by
  let g (x : ℝ) := x^((m:ℝ)-k)/(1+x)
  have hI : IntegrableOn g (Ioi (0:ℝ)) := by
    have h := ExcursionBetaIntegrable.integrable_halfline_beta
      (x := (m:ℝ)+1-k) (by linarith) (by linarith)
    simpa only [show (m:ℝ)+1-k-1 = (m:ℝ)-k by ring] using h
  have hg (x : ℝ) (hx : 0 < x) : 0 ≤ g x :=
    div_nonneg (Real.rpow_nonneg hx.le _) (by linarith)
  let C := ∫ x in Ioi (0:ℝ), g x
  have hC : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi (fun x hx => hg x hx)
  refine ⟨C,hC,fun y hy => ?_⟩
  have hJ : IntegrableOn (fun x : ℝ => x^m/(1+x)) (Ioo 0 y) := by
    have hc : ContinuousOn (fun x : ℝ => x^m/(1+x)) (Icc 0 y) :=
      (continuous_pow m).continuousOn.div (continuous_const.add continuous_id).continuousOn
        (fun x hx => by
          change (1+x : ℝ) ≠ 0
          exact (show 0 < (1+x : ℝ) by linarith [hx.1]).ne')
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hb : 0 ≤ ∫ x in Ioo 0 y, x^m/(1+x) :=
    setIntegral_nonneg measurableSet_Ioo (fun x hx => div_nonneg (pow_nonneg hx.1.le _) (by linarith [hx.1]))
  have he := signed_remainder_eq_Ioo m hy
  have hm : |(-1 : ℝ)|^m = 1 := by norm_num
  have ha := congrArg abs he
  rw [abs_mul, abs_pow, hm,one_mul,abs_of_nonneg hb] at ha
  rw [ha,mul_comm, ← integral_const_mul]
  have hs : Ioo 0 y ⊆ Ioi 0 := fun x hx => hx.1
  have hI2 : IntegrableOn (fun x => y^k*g x) (Ioi (0:ℝ)) := hI.const_mul (y^k)
  have hDom (x : ℝ) (hx : x ∈ Ioo 0 y) : x^m/(1+x) ≤ y^k*g x := by
    have h := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.1.le hx.2.le hk.le) (hg x hx.1)
    refine le_trans (le_of_eq ?_) h
    unfold g
    rw [← mul_div_assoc,mul_comm (x^k),← Real.rpow_add hx.1,
      show (m:ℝ)-k+k = m by ring, Real.rpow_natCast]
  exact (setIntegral_mono_on hJ (hI2.mono_set hs) measurableSet_Ioo hDom).trans
    (setIntegral_mono_set hI2
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact mul_nonneg (Real.rpow_nonneg hy _) (hg x hx))
      (ae_of_all _ fun x hx => (hs hx : x ∈ Ioi 0)))

theorem log_remainder_diff_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ) (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (m : ℕ) {k : ℝ} (hk : 0 < k) (hl : (m:ℝ) < k) (hu : k < (m:ℝ)+1)
    (hkI : Integrable (fun x => (A 0 x)^k) μ) (hkMom : (∫ x, (A 0 x)^k ∂μ) = 1)
    (n : ℕ) :
    Integrable (fun z : Ω × ℝ => (remainder m (partialSum A (n+1) z.1*z.2) -
        remainder m (partialSum A n z.1*z.2))*z.2^(-1-k))
      (μ.prod (volume.restrict (Ioi (0:ℝ)))) := by
  let c := Real.pi/(k*Real.sin (Real.pi*k))
  let f (n : ℕ) (x : Ω) (y : ℝ) := remainder m (partialSum A n x*y)*y^(-1-k)
  have hF (n : ℕ) : Integrable (fun z : Ω × ℝ => f n z.1 z.2) (μ.prod (volume.restrict (Ioi 0))) ∧
      IntegrableOn (fun y => ∫ x, f n x y ∂μ) (Ioi (0:ℝ)) ∧
      (∫ y in Ioi (0:ℝ), ∫ x, f n x y ∂μ) = (∫ x, (partialSum A n x)^k ∂μ) * c := by
    have mp (d : ℕ) : Measurable (fun y => polynomial y d) := by
      induction d with
      | zero => exact measurable_const
      | succ d ih => simp only [polynomial]; fun_prop
    have mR : Measurable (remainder m) :=
      (Real.measurable_log.comp (measurable_const.add measurable_id)).sub (mp m)
    have hp0 (d : ℕ) : polynomial 0 d = 0 := by
      induction d with
      | zero => rfl
      | succ d ih => simp [polynomial, ih]
    have hR0 : remainder m 0 = 0 := by simp [remainder,hp0]
    have hM := ExcursionLogScalingTonelli.log_remainder_scaling_value m hk hl hu
    have h := ExcursionMellinScale.scale_expect μ _ mR hR0 hk hM.1 (partialSum A n)
      (ExcursionAffine.measurable_partialSum A hm n)
      (fun x => Finset.sum_nonneg (fun a _ => Finset.prod_nonneg (fun i _ => ha i x)))
      (ExcursionSecondMellinFactor.prefix_integrable μ A hm ha hi hd hk hkI hkMom n)
    simpa [f,c,hM.2] using h
  have h := (hF (n+1)).1.sub (hF n).1
  exact h.congr (ae_of_all _ (fun z => by dsimp only [f,Pi.sub_apply]; ring))

theorem log_remainder_difference {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ) (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (m : ℕ) {k : ℝ} (hk : 0 < k) (hl : (m:ℝ) < k) (hu : k < (m:ℝ)+1)
    (hkI : Integrable (fun x => (A 0 x)^k) μ) (hkMom : (∫ x, (A 0 x)^k ∂μ) = 1)
    (n : ℕ) :
    (∫ y in Ioi (0:ℝ), ∫ x,
      remainder m (partialSum A (n+1) x*y)*y^(-1-k) -
        remainder m (partialSum A n x*y)*y^(-1-k) ∂μ) =
      (∫ x, ExcursionIncrement.inc k (partialSum A (n+1) x-1) ∂μ) * (Real.pi/(k*Real.sin (Real.pi*k))) := by
  let c := Real.pi/(k*Real.sin (Real.pi*k))
  let f (n : ℕ) (x : Ω) (y : ℝ) := remainder m (partialSum A n x*y)*y^(-1-k)
  have hF (n : ℕ) : Integrable (fun z : Ω × ℝ => f n z.1 z.2) (μ.prod (volume.restrict (Ioi 0))) ∧
      IntegrableOn (fun y => ∫ x, f n x y ∂μ) (Ioi (0:ℝ)) ∧
      (∫ y in Ioi (0:ℝ), ∫ x, f n x y ∂μ) = (∫ x, (partialSum A n x)^k ∂μ) * c := by
    have mp (d : ℕ) : Measurable (fun y => polynomial y d) := by
      induction d with
      | zero => exact measurable_const
      | succ d ih => simp only [polynomial]; fun_prop
    have mR : Measurable (remainder m) :=
      (Real.measurable_log.comp (measurable_const.add measurable_id)).sub (mp m)
    have hp0 (d : ℕ) : polynomial 0 d = 0 := by
      induction d with
      | zero => rfl
      | succ d ih => simp [polynomial, ih]
    have hR0 : remainder m 0 = 0 := by simp [remainder,hp0]
    have hM := ExcursionLogScalingTonelli.log_remainder_scaling_value m hk hl hu
    have h := ExcursionMellinScale.scale_expect μ _ mR hR0 hk hM.1 (partialSum A n)
      (ExcursionAffine.measurable_partialSum A hm n)
      (fun x => Finset.sum_nonneg (fun a _ => Finset.prod_nonneg (fun i _ => ha i x)))
      (ExcursionSecondMellinFactor.prefix_integrable μ A hm ha hi hd hk hkI hkMom n)
    simpa [f,c,hM.2] using h
  change (∫ y in Ioi (0:ℝ), ∫ x, f (n+1) x y - f n x y ∂μ) = _
  have h1 (n : ℕ) : ∀ᵐ y ∂(volume.restrict (Ioi (0:ℝ))), Integrable (fun x => f n x y) μ :=
    ((integrable_prod_iff' (hF n).1.1).mp (hF n).1).1
  rw [integral_congr_ae (show (fun y => ∫ x, f (n+1) x y - f n x y ∂μ) =ᵐ[volume.restrict (Ioi (0:ℝ))]
    (fun y => (∫ x, f (n+1) x y ∂μ) - (∫ x, f n x y ∂μ)) from by
      filter_upwards [h1 (n+1),h1 n] with y hy hz
      exact integral_sub hy hz)]
  rw [integral_sub (hF (n+1)).2.1 (hF n).2.1,(hF (n+1)).2.2,(hF n).2.2, ← sub_mul,
    ExcursionSecondMellinFactor.critical_increment μ A hm ha hi hd hk hkI hkMom]

theorem iter_log_mellin {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ) (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    {k : ℝ} (hk : 0 < k) (hu : k < 1)
    (hkI : Integrable (fun x => (A 0 x)^k) μ) (hkMom : (∫ x, (A 0 x)^k ∂μ) = 1)
    (n : ℕ) :
    (∫ y in Ioi (0:ℝ), ∫ x, Real.log (1+RareExcursionComposition.forced
      (fun i => A i x) 0 y n)*y^(-1-k) ∂μ) =
      (∫ x, ExcursionIncrement.inc k (partialSum A (n+1) x-1) ∂μ) * (Real.pi/(k*Real.sin (Real.pi*k))) := by
  rw [← log_remainder_difference μ A hm ha hi hd 0 hk (by simpa using hk) (by simpa using hu) hkI hkMom]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have hQ (m : ℕ) :
      RareExcursionComposition.prod (fun i => A i x) m = ∏ i ∈ Finset.range m, A i x := by
    induction m with
    | zero => simp [RareExcursionComposition.prod]
    | succ m ih => rw [RareExcursionComposition.prod,ih,Finset.prod_range_succ,mul_comm]
  have hS (m : ℕ) : RareExcursionComposition.sum (fun i => A i x) m = partialSum A m x := by
    induction m with
    | zero => simp [RareExcursionComposition.sum,partialSum]
    | succ m ih =>
      rw [RareExcursionComposition.sum,ih,hQ]
      exact (Finset.sum_range_succ (fun j => ∏ i ∈ Finset.range j, A i x) m).symm
  have hF (m : ℕ) : RareExcursionComposition.forced (fun i => A i x) 0 y m =
      RareExcursionComposition.iter (fun i => A i x) y m := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [RareExcursionComposition.forced,ih,zero_add,RareExcursionComposition.iter]
  have hh := RareExcursionComposition.one_add_formula (fun i => A i x) (fun i => ha i x)
    (le_of_lt hy) n
  have hplus (m : ℕ) : 0 < 1 + RareExcursionComposition.sum (fun i => A i x) m*y :=
    RareExcursionComposition.den_pos (fun i => A i x) (fun i => ha i x) (le_of_lt hy) m
  dsimp only
  rw [hF,hh,Real.log_div (hplus (n+1)).ne' (hplus n).ne', hS,hS]
  simp [remainder,polynomial,sub_mul]

theorem iter_log_mellin_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ) (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))) {k : ℝ} (hk : 0 < k) (hu : k < 1)
    (hkI : Integrable (fun x => (A 0 x)^k) μ) (hkMom : (∫ x, (A 0 x)^k ∂μ) = 1) :
    Tendsto (fun n => ∫ y in Ioi (0:ℝ), ∫ x, Real.log (1+RareExcursionComposition.forced
      (fun i => A i x) 0 y n)*y^(-1-k) ∂μ) atTop
      (𝓝 ((∫ x, ExcursionIncrement.inc k (perpetuity A x-1) ∂μ) * (Real.pi/(k*Real.sin (Real.pi*k))))) := by
  simp_rw [iter_log_mellin μ A hm ha hi hd hk hu hkI hkMom]
  exact (subcritical_increment_limit_from_root A hm ha hi hd hnot hk hu.le hkI hkMom).mul_const _

end ExcursionMellinLogFactor
end
