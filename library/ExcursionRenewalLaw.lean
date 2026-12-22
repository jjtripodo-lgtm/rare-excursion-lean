module

public import ExcursionRenewalVisits
public import ExcursionPhysicalInteger
public import ExcursionNonlinearCap

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Matrix.Norms.Operator
noncomputable section
namespace ExcursionRenewalLaw
open ExcursionRenewalLinear ExcursionOccupationBound ExcursionPerpetuityAtRoot
open ExcursionManuscriptCoupling ExcursionNonlinearStationary ExcursionTaylorBridge
open ExcursionPhysicalCorrector ExcursionUniformRemainder

/-- The resonant Taylor coefficient depends differentiably on the coupling. -/
theorem coefficient_rate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ) (n : ℕ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝 0, |jet (R μ A n t) (n+1) - jet (R μ A n 0) (n+1)| ≤ C * |t| := by
  suffices hd : DifferentiableAt ℝ (fun t : ℝ => jet (R μ A n t) (n+1)) 0 by
    obtain ⟨C,hC,hO⟩ := hd.isBigO_sub.exists_nonneg
    refine ⟨C,hC,?_⟩
    filter_upwards [hO.bound] with t ht
    simpa only [Real.norm_eq_abs, sub_zero] using ht
  let F (j : Fin n) (t y : ℝ) := -analyticCandidate n (moments μ A) (-t) j *
    (moments μ A j.val * (-(t+y)/(1+y))^(j.val+1) - (-y)^(j.val+1))
  have hD (j : Fin n) (t : ℝ) :
      iteratedDeriv (n+1) (F j t) 0 =
        -analyticCandidate n (moments μ A) (-t) j *
        (moments μ A j.val *
          iteratedDeriv (n+1) (fun y : ℝ => (-(t+y)/(1+y))^(j.val+1)) 0 -
          iteratedDeriv (n+1) (fun y : ℝ => (-y)^(j.val+1)) 0) := by
    have h₁ := (((ratio_pow_uniform (n+1) (j.val+1)).smooth t).contDiffAt
      (isOpen_Ioi.mem_nhds (show (0:ℝ) ∈ Ioi (-1:ℝ) by norm_num))).of_le
      (show ((n+1:ℕ):WithTop ℕ∞) ≤ ⊤ from le_top)
    have h₂ : ContDiffAt ℝ (n+1:ℕ) (fun y : ℝ => (-y)^(j.val+1)) 0 :=
      (contDiff_id.neg.pow _).contDiffAt
    unfold F
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_sub (contDiffAt_const.mul h₁) h₂,
      iteratedDeriv_const_mul_field]
  have hDer (t : ℝ) : iteratedDeriv (n+1) (R μ A n t) 0 =
      iteratedDeriv (n+1) (fun y : ℝ => Real.log (1+y)) 0 +
        ∑ j : Fin n, iteratedDeriv (n+1) (F j t) 0 := by
    have hFunc : R μ A n t = (fun y => Real.log (1+y)+(∑ j : Fin n, F j t y)-B μ A n t) := by
      funext y
      exact original_rational_form μ A n hA t y
    have hLog : ContDiffAt ℝ (n+1:ℕ) (fun y : ℝ => Real.log (1+y)) 0 :=
      (strip_log.contDiffAt (isOpen_Ioi.mem_nhds (show (0:ℝ) ∈ Ioi (-1:ℝ) by norm_num))).of_le le_top
    have hFin (j : Fin n) : ContDiffAt ℝ (n+1:ℕ) (F j t) 0 := by
      have h₁ := (((ratio_pow_uniform (n+1) (j.val+1)).smooth t).contDiffAt
        (isOpen_Ioi.mem_nhds (show (0:ℝ) ∈ Ioi (-1:ℝ) by norm_num))).of_le
        (show ((n+1:ℕ):WithTop ℕ∞) ≤ ⊤ from le_top)
      have h₂ : ContDiffAt ℝ (n+1:ℕ) (fun y : ℝ => (-y)^(j.val+1)) 0 :=
        (contDiff_id.neg.pow _).contDiffAt
      exact contDiffAt_const.mul ((contDiffAt_const.mul h₁).sub h₂)
    have hs : ContDiffAt ℝ (n+1:ℕ) (fun y => ∑ j : Fin n, F j t y) 0 :=
      ContDiffAt.sum (fun j _ => hFin j)
    rw [hFunc,iteratedDeriv_fun_sub (hLog.add hs) contDiffAt_const, iteratedDeriv_const,
      iteratedDeriv_fun_add hLog hs, iteratedDeriv_fun_sum (fun j _ => hFin j)]
    simp
  have hratio (j i : ℕ) : Differentiable ℝ
      (fun t : ℝ => iteratedDeriv (i+1) (fun y : ℝ => (-(t+y)/(1+y))^(j+1)) 0) := by
    have h (t : ℝ) :
        iteratedDeriv (i+1) (fun y : ℝ => (-(t+y)/(1+y))^(j+1)) 0 =
          (-1:ℝ)^(i+1) * ((i+1).factorial * matrixKernel j i (-t)) := by
      have he : (fun y : ℝ => (-(t+y)/(1+y))^(j+1)) = (fun y : ℝ => ((-t + -y)/(1- -y))^(j+1)) := by
        funext y
        rw [← neg_add, sub_neg_eq_add]
      rw [he, iteratedDeriv_comp_neg (i+1) (fun u : ℝ => ((-t+u)/(1-u))^(j+1)) 0,
        neg_zero, fractional_kernel_actual j (i+1) i le_rfl]
      rfl
    simp only [h]
    unfold matrixKernel
    fun_prop
  have hc (j : Fin n) : DifferentiableAt ℝ (fun t => iteratedDeriv (n+1) (F j t) 0) 0 := by
    have hneg : DifferentiableAt ℝ (fun t : ℝ => -t) 0 := differentiableAt_id.neg
    have h0 : DifferentiableAt ℝ (fun s => analyticCandidate n (moments μ A) s j) (-(0:ℝ)) := by
      rw [neg_zero]
      exact (corrector_analytic n _ hm j).differentiableAt
    have hd : DifferentiableAt ℝ (fun t => analyticCandidate n (moments μ A) (-t) j) 0 :=
      DifferentiableAt.fun_comp' (g := fun s => analyticCandidate n (moments μ A) s j) (0:ℝ) h0 hneg
    simp only [hD]
    exact hd.neg.mul (((hratio j.val n) 0).const_mul _ |>.sub_const _)
  unfold jet
  simp only [hDer]
  apply DifferentiableAt.div_const
  apply DifferentiableAt.const_add
  exact DifferentiableAt.fun_sum (fun j _ => hc j)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Ω → ℝ}

theorem tailX_law {κ : ℝ} (h : Root μ A κ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f (tailX A x) ∂μ) = ∫ x, f (perpetuity A x - 1) ∂μ := by
  have hs := ExcursionAffine.shift_law A h.meas h.nonneg h.indep h.same h.nontrivial h.pos h.int h.root
  have mA := perpetuity_measurable A h.meas
  have mB := perpetuity_measurable (fun i => A (i+1)) (fun i => h.meas (i+1))
  have hg : Measurable (fun u : ℝ => f (u-1)) := hf.comp (measurable_id.sub measurable_const)
  change (∫ x, (fun u : ℝ => f (u-1)) (perpetuity (fun i => A (i+1)) x) ∂μ) =
    ∫ x, (fun u : ℝ => f (u-1)) (perpetuity A x) ∂μ
  rw [← integral_map mB.aemeasurable hg.aestronglyMeasurable,
    ← integral_map mA.aemeasurable hg.aestronglyMeasurable, hs]

/-- Uniform power tail of the stationary affine variable, for every law. -/
theorem tailX_tail {κ : ℝ} (h : Root μ A κ) (hk1 : 1 ≤ κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ y > 0, (μ {x | y < tailX A x}).toReal ≤ K/y^κ := by
  obtain ⟨K,hK,hT⟩ := h.tail hk1
  refine ⟨K,hK,fun y hy => ?_⟩
  have hs := ExcursionAffine.shift_law A h.meas h.nonneg h.indep h.same h.nontrivial h.pos h.int h.root
  have mA := perpetuity_measurable A h.meas
  have mB := perpetuity_measurable (fun i => A (i+1)) (fun i => h.meas (i+1))
  have he := congrArg (fun ν : Measure ℝ => ν (Ioi (y+1))) hs
  rw [Measure.map_apply mA measurableSet_Ioi, Measure.map_apply mB measurableSet_Ioi] at he
  have hle : μ {x | y < tailX A x} ≤ ENNReal.ofReal (K * (y⁻¹)^κ) := by
    calc
      _ = μ (perpetuity (fun i => A (i+1)) ⁻¹' Ioi (y+1)) := by
        congr 1; ext x
        change y < _ - 1 ↔ y+1 < _
        exact lt_sub_iff_add_lt
      _ = μ (perpetuity A ⁻¹' Ioi (y+1)) := he.symm
      _ ≤ μ {x | 1 < y⁻¹ * perpetuity A x} := by
        apply measure_mono
        intro x hx
        change y+1 < perpetuity A x at hx
        change 1 < y⁻¹ * perpetuity A x
        rw [inv_mul_eq_div, one_lt_div hy]
        linarith
      _ ≤ _ := hT _ (inv_nonneg.mpr hy.le)
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by positivity), Real.inv_rpow hy.le, ← div_eq_mul_inv] at h2
  exact h2

/-- The nonlinear recursion changes the capped moment only by `O(t^k)`. -/
theorem nonlinear_cost {k : ℕ} (hk : 0 < k) (h : Root μ A (k:ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      |(∫ x, (min (t * tailX A x) 1)^k ∂μ) - ∫ x, (min (stationaryY A t x) 1)^k ∂μ| ≤ C * t^(k:ℝ) := by
  have hk0 : 0 < (k:ℝ) := h.pos
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  let p : ℝ := 3*(k:ℝ)/4
  have hp0 : 0 < p := by dsimp [p]; linarith
  have hp : (k:ℝ)/2 < p := by dsimp [p]; linarith
  have hpk : p < (k:ℝ) := by dsimp [p]; linarith
  obtain ⟨K,hK,htail⟩ := tailX_tail h hk1
  obtain ⟨mX,hX,hinputs⟩ := actual_scalar_inputs μ A h.meas h.nonneg h.indep h.same h.nontrivial
    hk0 hp0 hpk h.int h.root
  have hEvenTail : ∀ r > 0, μ {x | r < tailX A x} ≤ ENNReal.ofReal (K*r^(-(k:ℝ))) := by
    intro r hr
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.rpow_neg hr.le, div_eq_mul_inv] using htail r hr
  obtain ⟨M,hM⟩ := coupling_from_actual_scalar μ A h.meas h.nonneg h.indep h.same h.nontrivial
    hk0 hp hpk h.int h.root ⟨_, fun t ht => ExcursionForcingBound.integrated_envelope μ (tailX A)
      (fun x => t*tailX A x) (measurable_const.mul mX) ht.1 ht.2 hp0 hpk (by linarith) hK.le
      (hX.mono (fun _ hx => mul_nonneg ht.1.le hx)) (.of_forall (fun _ => le_rfl)) hEvenTail⟩
  have hY : ∀ t ∈ Ioc (0:ℝ) 1, Measurable (stationaryY A t) ∧
      (∀ᵐ x ∂μ, 0 ≤ stationaryY A t x ∧ stationaryY A t x ≤ t * tailX A x) ∧
      Integrable (fun x => |t * tailX A x - stationaryY A t x|^p) μ ∧
      (∫ x, |t * tailX A x - stationaryY A t x|^p ∂μ) ≤ M * t^(k:ℝ) := by
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    have mY : Measurable (stationaryY A t) := limit_measurable ht' (fun i => A (i+1))
      (fun i => h.meas (i+1)) (fun i => h.nonneg (i+1))
    have hn : ∀ᵐ x ∂μ, 0 ≤ stationaryY A t x ∧ stationaryY A t x ≤ t * tailX A x := by
      filter_upwards [(hinputs t ht').1] with x hx
      exact ⟨limit_nonneg ht' (fun i => A (i+1) x) (fun i => h.nonneg (i+1) x), hx⟩
    refine ⟨mY, hn, ?_, ?_⟩
    · apply (hinputs t ht').2.mono'
      · have hd : Measurable (fun x => |t * tailX A x - stationaryY A t x|) :=
          continuous_abs.measurable.comp ((measurable_const.mul mX).sub mY)
        exact ((Real.continuous_rpow_const hp0.le).measurable.comp hd).aestronglyMeasurable
      · filter_upwards [hn] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_nonneg (sub_nonneg.mpr hx.2)]
        exact Real.rpow_le_rpow (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1) hp0.le
    · simpa only [abs_sub_comm (t * tailX A _) (stationaryY A t _)] using hM t ht
  have cI (Z : Ω → ℝ) (hZ : Measurable Z) (hn : ∀ᵐ x ∂μ, 0 ≤ Z x) :
      Integrable (fun x => (min (Z x) 1)^k) μ := by
    apply Integrable.of_bound ((hZ.min measurable_const).pow_const _).aestronglyMeasurable 1
    filter_upwards [hn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_min hx zero_le_one) _)]
    exact pow_le_one₀ (le_min hx zero_le_one) (min_le_right _ _)
  have hlow : ∀ t ∈ Ioc (0:ℝ) 1, (∫ x, (min (stationaryY A t x) 1)^k ∂μ) ≤
      ∫ x, (min (t * tailX A x) 1)^k ∂μ := by
    intro t ht
    obtain ⟨mY,hn,_,_⟩ := hY t ht
    apply integral_mono_ae (cI _ mY (hn.mono fun _ h => h.1))
      (cI _ (measurable_const.mul mX) (hn.mono fun _ h => h.1.trans h.2))
    filter_upwards [hn] with x hx
    exact pow_le_pow_left₀ (le_min hx.1 zero_le_one) (min_le_min_right _ hx.2) _
  by_cases hp1 : p ≤ 1
  · refine ⟨(k:ℝ)*|M|, by positivity, fun t ht => ?_⟩
    obtain ⟨mY,hn,iD,hD⟩ := hY t ht
    have mTX : Measurable (fun x => t * tailX A x) := measurable_const.mul mX
    rw [abs_of_nonneg (sub_nonneg.mpr (hlow t ht)),
      ← integral_sub (cI (fun x => t * tailX A x) mTX (hn.mono fun _ h => h.1.trans h.2))
        (cI _ mY (hn.mono fun _ h => h.1))]
    calc
      _ ≤ ∫ x, (k:ℝ) * |t * tailX A x - stationaryY A t x|^p ∂μ := by
        apply integral_mono_ae ((cI (fun x => t * tailX A x) mTX (hn.mono fun _ h => h.1.trans h.2)).sub
          (cI _ mY (hn.mono fun _ h => h.1))) (iD.const_mul _)
        filter_upwards [hn] with x hx
        rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
        exact ExcursionNonlinearCap.cap_small_p hx.1 hx.2 k hp0 hp1
      _ = (k:ℝ) * ∫ x, |t * tailX A x - stationaryY A t x|^p ∂μ := integral_const_mul _ _
      _ ≤ (k:ℝ) * (|M| * t^(k:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hk0.le
        exact hD.trans (mul_le_mul_of_nonneg_right (le_abs_self M) (Real.rpow_nonneg ht.1.le _))
      _ = _ := by ring
  · have hp1' : 1 < p := lt_of_not_ge hp1
    let q := p.conjExponent
    have hq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1'
    let r : ℝ := (k-1:ℕ)*q
    have hr : (k:ℝ) < r := by
      have he : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub hk, Nat.cast_one]
      dsimp only [r, q]
      rw [he, Real.conjExponent, ← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hp1')]
      nlinarith
    let T := K/(1-(k:ℝ)/r)
    have hT : 0 ≤ T := by
      have : (k:ℝ)/r < 1 := (div_lt_one (hk0.trans hr)).mpr hr
      exact div_nonneg hK.le (by linarith)
    have hq0 : 0 < q := hq.symm.pos
    refine ⟨(k:ℝ)*(|M|/p + T/q), by positivity, fun t ht => ?_⟩
    obtain ⟨mY,hn,iD,hD⟩ := hY t ht
    have htk : 0 < t^(k:ℝ) := Real.rpow_pos_of_pos ht.1 _
    rw [abs_of_nonneg (sub_nonneg.mpr (hlow t ht))]
    have hh := ExcursionNonlinearCap.cap_young_integral μ (fun x => t * tailX A x) (stationaryY A t)
      (measurable_const.mul mX) mY hn k hq iD
    have hB := ExcursionNonlinearCap.stronger_capped_moment μ (fun x => t * tailX A x)
      (measurable_const.mul mX) (hn.mono fun _ h => h.1.trans h.2) hk0 hr (B := K * t^(k:ℝ)) (by
        intro y hy
        have h1 := htail (y/t) (div_pos hy ht.1)
        have h2 : {x | y/t < tailX A x} = {x | y < t * tailX A x} := by
          ext x
          exact (div_lt_iff₀ ht.1).trans (by rw [mul_comm]; rfl)
        rw [h2, Real.div_rpow hy.le ht.1.le, div_div_eq_mul_div] at h1
        exact h1)
    unfold ExcursionNonlinearCap.clip at hh hB
    refine hh.trans ?_
    have h1 : (∫ x, |t * tailX A x - stationaryY A t x|^p ∂μ)/p ≤ |M|/p * t^(k:ℝ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (hD.trans (mul_le_mul_of_nonneg_right (le_abs_self M) htk.le)) hp0.le
    have h2 : (∫ x, (min (t * tailX A x) 1)^r ∂μ)/q ≤ T/q * t^(k:ℝ) := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hq0.le
      refine hB.trans_eq ?_
      dsimp only [T]
      ring
    calc
      _ ≤ (k:ℝ) * (|M|/p * t^(k:ℝ) + T/q * t^(k:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hk0.le
      _ = _ := by ring

theorem residual_error {n : ℕ} (h : Root μ A ((n+1:ℕ):ℝ))
    (R : ℝ → ℝ → ℝ) (mR : ∀ t, Measurable (R t)) (a : ℝ → ℝ) {a0 M : ℝ} (hM : 0 ≤ M)
    (hA0 : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 a0))
    (hnear : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ Icc (0:ℝ) 1,
      |R t y - a t * y^(n+1)| ≤ M*y^(n+2))
    (hfar : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y > 1, |R t y| ≤ M*(1+y^n+Real.log (1+y))) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      |a t * (∫ x, (min (stationaryY A t x) 1)^(n+1) ∂μ) - ∫ x, R t (stationaryY A t x) ∂μ| ≤
        C * t^((n+1:ℕ):ℝ) := by
  classical
  have hA := h.meas
  have ha := h.nonneg
  let k : ℝ := ((n+1:ℕ):ℝ)
  let p : ℝ := (n:ℝ)+1/2
  let q : ℝ := ((n+2:ℕ):ℝ)
  have hp : 0 < p := by dsimp [p]; positivity
  have hpk : p < k := by dsimp [p,k]; push_cast; linarith
  have hkq : k < q := by dsimp [k,q]; push_cast; norm_num
  have hk := hp.trans hpk
  obtain ⟨_,_,hinputs⟩ := actual_scalar_inputs μ A h.meas h.nonneg h.indep h.same h.nontrivial
    hk hp hpk h.int h.root
  obtain ⟨K,hK,hTail⟩ := tailX_tail h (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
  have heTail : ∀ r > 0, μ {x | r < tailX A x} ≤ ENNReal.ofReal (K*r^(-k)) := by
    intro r hr
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.rpow_neg hr.le,div_eq_mul_inv] using hTail r hr
  let bound : ℝ := M*(2+(2:ℝ)^p/p)+(|a0|+1)+M
  have hbound : 0 ≤ bound := by dsimp [bound]; positivity
  refine ⟨bound * (K*(q/(q-k)+1+p/(k-p))), ?_⟩
  have haa : ∀ᶠ t in 𝓝[>] (0:ℝ), |a t| ≤ |a0|+1 := by
    filter_upwards [(Metric.tendsto_nhds.mp hA0) 1 zero_lt_one] with t ht
    rw [Real.dist_eq] at ht
    have h := abs_add_le (a t-a0) a0
    rw [sub_add_cancel] at h
    linarith
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t h₀ h₁
    exact ⟨h₀,h₁.le⟩
  filter_upwards [hw,haa,hnear,hfar] with t ht hta htn htf
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  let U := ExcursionManuscriptCoupling.stationaryY A t
  have mU : Measurable U := ExcursionNonlinearStationary.limit_measurable ht' (fun i => A (i+1))
    (fun i => hA (i+1)) (fun i => ha (i+1))
  have hUn : ∀ x, 0 ≤ U x := fun x => ExcursionNonlinearStationary.limit_nonneg ht'
    (fun i => A (i+1) x) (fun i => ha (i+1) x)
  let W := fun x => a t * (min (U x) 1)^(n+1) - R t (U x)
  have mW : Measurable W :=
    (measurable_const.mul ((mU.min measurable_const).pow_const _)).sub ((mR t).comp mU)
  have hWe : ∀ᵐ x ∂μ, |W x| ≤ bound *
      ((min (U x) 1)^q + (if 1 < U x then U x else 0)^p) := by
    refine ae_of_all _ fun x => ?_
    let y := U x
    have hy := hUn x
    change |a t * (min y 1)^(n+1) - R t y| ≤ bound*((min y 1)^q + (if 1 < y then y else 0)^p)
    by_cases hb : 1 < y
    · rw [min_eq_right hb.le,one_pow,mul_one,Real.one_rpow,ite_eq_left hb]
      have hpow : 1 ≤ y^p := Real.one_le_rpow hb.le hp.le
      have hny : y^n ≤ y^p := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hb.le (by dsimp [p]; linarith)
      have hlog : Real.log (1+y) ≤ ((2:ℝ)^p/p)*y^p := by
        refine (Real.log_le_rpow_div (by linarith) hp).trans ?_
        refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith)
          (show 1+y ≤ 2*y by linarith) hp.le) hp.le).trans_eq ?_
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hy]; ring
      calc
        _ ≤ |a t| + |R t y| := abs_sub _ _
        _ ≤ (|a0|+1) + M*(1+y^n+Real.log (1+y)) :=
          add_le_add hta (htf y hb)
        _ ≤ (|a0|+1) + M*((2+(2:ℝ)^p/p)*y^p) := by
          gcongr
          rw [add_mul,two_mul]
          linarith
        _ ≤ bound*(1+y^p) := by
          dsimp [bound]
          have hC : 0 ≤ M*(2+(2:ℝ)^p/p) := by positivity
          nlinarith [mul_nonneg (by positivity : 0 ≤ (|a0|+1)) (Real.rpow_nonneg hy p),
            mul_nonneg hM (Real.rpow_nonneg hy p)]
    · have hb' : y ≤ 1 := le_of_not_gt hb
      rw [min_eq_left hb',ite_eq_right hb,Real.zero_rpow hp.ne',add_zero,
        abs_sub_comm,Real.rpow_natCast]
      exact (htn y ⟨hy,hb'⟩).trans
        (mul_le_mul_of_nonneg_right (by
          dsimp [bound]
          have hz : 0 ≤ M*(2+(2:ℝ)^p/p) := by positivity
          linarith [abs_nonneg a0]) (pow_nonneg hy _))
  obtain ⟨iW,hW⟩ := ExcursionIntegerResidual.scaled_error μ (ExcursionManuscriptCoupling.tailX A) U W mU mW
    ht.1 hp hpk hkq hK.le hbound (ae_of_all _ hUn) (hinputs t ht').1 heTail hWe
  have iCap : Integrable (fun x => a t * (min (U x) 1)^(n+1)) μ := by
    apply Integrable.of_bound
      (measurable_const.mul ((mU.min measurable_const).pow_const _)).aestronglyMeasurable |a t|
    filter_upwards with x
    change ‖a t * (min (U x) 1)^(n+1)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (le_min (hUn x) zero_le_one) _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (le_min (hUn x) zero_le_one) (min_le_right _ _))
  have iR : Integrable (fun x => R t (U x)) μ := by
    convert iCap.sub iW using 1
    ext x
    change _ = a t * (min (U x) 1)^(n+1) - W x
    dsimp [W]
    ring
  change |a t * (∫ x, (min (U x) 1)^(n+1) ∂μ) - ∫ x, R t (U x) ∂μ| ≤ _
  rw [← integral_const_mul,← integral_sub iCap iR]
  exact hW

/-- **Renewal law at an integer root.** For iid nonnegative multipliers with `E A^(n+1) = 1`, not
almost surely one, the Lyapunov exponent minus its regular polynomial equals
`(-1)^n (Δ²/(n+1)) t^(n+1)` times the renewal function, with error `O(t^(n+1))`. Neither a finite
logarithmic moment nor a nonarithmetic law is assumed. The singular term always dominates. -/
theorem integer_root_law {n : ℕ} (h : Root μ A ((n+1:ℕ):ℝ)) :
    let k : ℝ := ((n+1:ℕ):ℝ)
    let P := fun t => ∑ j ∈ Finset.range n, jet (B μ (A 0) n) (j+1)*t^(j+1)
    (∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ x ∂μ,
      Tendsto (fun m => ExcursionTerminalCorrection.growth (Real.sqrt t) (fun i => A i x) m)
        atTop (𝓝 (ExcursionPhysicalLambda.stationaryRate μ A t))) ∧
    1 ≤ delta μ A k ∧
    (∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      |ExcursionPhysicalLambda.stationaryRate μ A t - P t -
        (-1:ℝ)^n * ((delta μ A k)^2 / k) * (t^k * visits μ A k t)| ≤ C * t^k) ∧
    Tendsto (visits μ A k) (𝓝[>] 0) atTop := by
  intro k P
  have hk1 : 1 ≤ k := by dsimp [k]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hk := h.pos
  have hki := h.int
  have hroot := h.root
  refine ⟨fun t ht => ExcursionPhysicalLambda.actual_top_lyapunov μ A h.meas h.nonneg h.indep h.same
    h.nontrivial hk hki hroot ht, h.one_le_delta hk1, ?_, h.visits_atTop hk1⟩
  let Δ := delta μ A k
  have hlower (j : Fin n) := ExcursionStrictMoment.subroot (A 0) (h.meas 0) (h.nonneg 0) h.nontrivial
    (p := ((j.val+1:ℕ):ℝ)) (by positivity)
    (show ((j.val+1:ℕ):ℝ) < k by
      dsimp only [k]
      exact_mod_cast Nat.succ_lt_succ j.isLt) hki hroot
  have hI (j : Fin n) : Integrable (fun x => (A 0 x)^(j.val+1)) μ := by
    simpa only [Real.rpow_natCast] using (hlower j).1
  have hm (j : Fin n) : moments μ (A 0) j.val ≠ 1 := by
    apply ne_of_lt
    simpa only [moments,Real.rpow_natCast] using (hlower j).2
  let R' := R μ (A 0) n
  let a := fun t => jet (R' t) (n+1)
  have mR (t : ℝ) : Measurable (R' t) := by
    dsimp only [R']
    rw [funext (original_rational_form μ (A 0) n hI t)]
    apply Measurable.sub
    · apply Measurable.add (Real.measurable_log.comp (measurable_const.add measurable_id))
      refine Finset.measurable_sum (M := ℝ) (Finset.univ : Finset (Fin n)) (fun j _ => ?_)
      fun_prop
    · exact measurable_const
  have hAc : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 (a 0)) :=
    (actual_integer_coefficient_continuous μ (A 0) n hI hm).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨M₁,hM₁,hnear⟩ := actual_integer_remainder μ (A 0) n hI hm
  obtain ⟨M₂,hM₂,hfar⟩ := actual_far_tail_bound μ (A 0) n hI hm
  let M := max M₁ M₂
  have hMn : 0 ≤ M := hM₁.trans (le_max_left _ _)
  have hne : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ Icc (0:ℝ) 1, |R' t y - a t * y^(n+1)| ≤ M*y^(n+2) := by
    filter_upwards [hnear.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with t ht y hy
    exact (ht y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hy.1 _))
  have hfa : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y > 1, |R' t y| ≤ M*(1+y^n+Real.log (1+y)) := by
    filter_upwards [hfar.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with t ht y hy
    exact (ht y hy.le).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (by positivity) (Real.log_nonneg (by linarith))))
  obtain ⟨C1,h1⟩ := residual_error h R' mR a hMn hAc hne hfa
  obtain ⟨C2,hC2,h2⟩ := coefficient_rate μ (A 0) n hI hm
  obtain ⟨C3,hC3,h3⟩ := nonlinear_cost (Nat.succ_pos n) h
  obtain ⟨C4,hC4,h4⟩ := h.linear_estimate hk1
  obtain ⟨C5,_,h5⟩ := ExcursionAnalyticB.actual_B_regular_remainder μ (A 0) n hI hm
  have hJet : a 0 = (-1:ℝ)^n * (Δ/k) := by
    have hJ := (ExcursionIntegerRoot.actual_iid_resonance A h.meas h.nonneg h.indep h.same h.nontrivial n
      (by simpa only [Real.rpow_natCast] using hki)
      (by simpa only [Real.rpow_natCast] using hroot)).2.2.2.2.1
    unfold a R'
    rw [ExcursionPhysicalInteger.physical_residual_eq_centered,neg_zero]
    simpa only [k,Δ,delta,ExcursionIncrement.inc,Real.rpow_natCast] using hJ
  -- a crude moment bound for the capped power
  let p := k - 1/2
  have hp : 0 < p := by dsimp [p]; linarith
  have hpk : p < k := by dsimp [p]; linarith
  let m := ∫ x, (perpetuity A x)^p ∂μ
  have hm0 : 0 ≤ m := by
    apply integral_nonneg_of_ae
    filter_upwards [h.one_le] with x hx
    exact Real.rpow_nonneg (by linarith) _
  have hcap : ∀ t > 0, (∫ x, (min (t * (perpetuity A x - 1)) 1)^k ∂μ) ≤ t^p * m := by
    intro t ht
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
    · filter_upwards [h.one_le] with x hx
      exact Real.rpow_nonneg (le_min (mul_nonneg ht.le (by linarith)) zero_le_one) _
    · exact (h.moment hp hpk).const_mul _
    · filter_upwards [h.one_le] with x hx
      have hx0 : 0 ≤ perpetuity A x := by linarith
      change (min (t * (perpetuity A x - 1)) 1)^k ≤ t^p * (perpetuity A x)^p
      rw [← Real.mul_rpow ht.le hx0]
      exact (cap_le_rpow hp hpk.le (mul_nonneg ht.le (by linarith))).trans
        (Real.rpow_le_rpow (mul_nonneg ht.le (by linarith)) (by nlinarith) hp.le)
  refine ⟨|C1| + C2*m + |a 0| * C3 + |a 0| * C4 + |C5|, ?_⟩
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t h₀ h₁
    exact ⟨h₀,h₁.le⟩
  filter_upwards [hw, h1, h2.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0),
    h5.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self : 𝓝[>] (0:ℝ) ≤ 𝓝[≥] 0)] with t ht e1 e2 e5
  have ht0 := ht.1
  have htk : 0 < t^k := Real.rpow_pos_of_pos ht0 _
  let Y := ∫ x, (min (stationaryY A t x) 1)^(n+1) ∂μ
  let X := ∫ x, (min (t * tailX A x) 1)^(n+1) ∂μ
  let V := t^k * visits μ A k t
  have e3 : |X - Y| ≤ C3 * t^k := h3 t ht
  have hXe : X = ∫ x, (min (t * (perpetuity A x - 1)) 1)^k ∂μ := by
    have hf : Measurable (fun u : ℝ => (min (t*u) 1)^(n+1)) :=
      ((measurable_const.mul measurable_id).min measurable_const).pow_const _
    have := tailX_law h _ hf
    simp only [k, Real.rpow_natCast]
    exact this
  have e4 : |X - Δ * V| ≤ C4 * t^k := by rw [hXe]; exact (h4 t ht0).2
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht0.le,ht.2⟩
  have hY0 : 0 ≤ Y := integral_nonneg fun x => pow_nonneg (le_min (limit_nonneg ht'
    (fun i => A (i+1) x) (fun i => h.nonneg (i+1) x)) zero_le_one) _
  have hYX : Y ≤ t^p * m := by
    have hYX' : Y ≤ X := by
      have hin := (actual_scalar_inputs μ A h.meas h.nonneg h.indep h.same h.nontrivial hk hp hpk
        hki hroot).2.2 t ht'
      have mX := (actual_scalar_inputs μ A h.meas h.nonneg h.indep h.same h.nontrivial hk hp hpk
        hki hroot).1
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun x => pow_nonneg (le_min (limit_nonneg ht'
          (fun i => A (i+1) x) (fun i => h.nonneg (i+1) x)) zero_le_one) _
      · have mTX : Measurable (fun x => t * tailX A x) := measurable_const.mul mX
        apply Integrable.of_bound ((mTX.min measurable_const).pow_const _).aestronglyMeasurable 1
        filter_upwards [hin.1] with x hx
        have hz : 0 ≤ t * tailX A x := (limit_nonneg ht' (fun i => A (i+1) x)
          (fun i => h.nonneg (i+1) x)).trans hx
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_min hz zero_le_one) _)]
        exact pow_le_one₀ (le_min hz zero_le_one) (min_le_right _ _)
      · filter_upwards [hin.1] with x hx
        exact pow_le_pow_left₀ (le_min (limit_nonneg ht' (fun i => A (i+1) x)
          (fun i => h.nonneg (i+1) x)) zero_le_one) (min_le_min_right _ hx) _
    exact hYX'.trans (hXe ▸ hcap t ht0)
  have e6 : |a t - a 0| * Y ≤ C2 * m * t^k := by
    have hpow : t * t^p ≤ t^k := by
      rw [mul_comm, ← Real.rpow_add_one ht0.ne']
      exact Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by dsimp [p]; linarith)
    rw [abs_of_pos ht0] at e2
    calc
      _ ≤ (C2*t) * (t^p*m) := mul_le_mul e2 hYX hY0 (mul_nonneg hC2 ht0.le)
      _ = C2*m*(t*t^p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg hC2 hm0)
  have hres := ExcursionPhysicalInteger.shifted_stationary_residual μ A h.meas h.nonneg h.indep h.same
    h.nontrivial n hki hroot ht'
  have hP : ExcursionAnalyticB.P (B μ (A 0) n) n t = P t :=
    ExcursionAnalyticB.physical_P_positive_degrees μ (A 0) n hI t
  rw [hP, ← Real.rpow_natCast] at e5
  let S := ∫ x, R' t (stationaryY A t x) ∂μ
  have e1' : |a t * Y - S| ≤ C1 * t^k := e1
  have hmain : ExcursionPhysicalLambda.stationaryRate μ A t - P t - (-1:ℝ)^n * (Δ^2/k) * V =
      -(a t * Y - S) + (a t - a 0)*Y + (-(a 0 * (X-Y))) + a 0 * (X-Δ*V) + (B μ (A 0) n t - P t) := by
    have hS : S = ExcursionPhysicalLambda.stationaryRate μ A t - B μ (A 0) n t := hres.symm
    have hc : (-1:ℝ)^n * (Δ^2/k) = a 0 * Δ := by rw [hJet]; ring
    rw [hc, hS]
    ring
  change |ExcursionPhysicalLambda.stationaryRate μ A t - P t - (-1:ℝ)^n * (Δ^2/k) * V| ≤ _
  rw [hmain]
  have q1 : |-(a t * Y - S)| ≤ |C1| * t^k := by
    rw [abs_neg]
    exact e1'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) htk.le)
  have q2 : |(a t - a 0)*Y| ≤ C2*m*t^k := by rw [abs_mul, abs_of_nonneg hY0]; exact e6
  have q3 : |-(a 0 * (X-Y))| ≤ |a 0| * C3*t^k := by
    rw [abs_neg, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left e3 (abs_nonneg _)
  have q4 : |a 0 * (X-Δ*V)| ≤ |a 0| * C4*t^k := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left e4 (abs_nonneg _)
  have q5 : |B μ (A 0) n t - P t| ≤ |C5| * t^k :=
    e5.trans (mul_le_mul_of_nonneg_right (le_abs_self _) htk.le)
  calc
    _ ≤ |-(a t * Y - S)| + |(a t - a 0)*Y| + |-(a 0 * (X-Y))| + |a 0 * (X-Δ*V)| + |B μ (A 0) n t - P t| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact abs_add_le _ _
    _ ≤ _ := by linarith

end ExcursionRenewalLaw
