module

public import ExcursionForcingBound
public import ExcursionActualIntegerCap

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace ExcursionIntegerResidual
noncomputable section
open Classical

theorem integrated_small_large {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (X U : Ω → ℝ) (hU : Measurable U)
    {t p q κ K : ℝ} (ht : 0<t) (hp : 0<p) (hpk : p<κ) (hkq : κ<q)
    (hK : 0≤K) (hn : ∀ᵐ x ∂ρ, 0≤U x) (hle : ∀ᵐ x ∂ρ, U x≤t*X x)
    (hTail : ∀ r>0, ρ {x | r<X x} ≤ ENNReal.ofReal (K*r^(-κ))) :
    let e := fun x => (min (U x) 1)^q + (if 1 < U x then U x else 0)^p
    Integrable e ρ ∧
    (∫ x, e x ∂ρ) ≤ (K*(q/(q-κ)+1+p/(κ-p)))*t^κ := by
  dsimp only
  let ν := Measure.map U ρ
  have : IsProbabilityMeasure ν := by
    constructor
    rw [Measure.map_apply hU MeasurableSet.univ, preimage_univ, measure_univ]
  have hnν : ∀ᵐ x ∂ν, 0 ≤ x :=
    (ae_map_iff hU.aemeasurable measurableSet_Ici).2 hn
  let m := K*t^κ
  have hm0 : 0 ≤ m := mul_nonneg hK (Real.rpow_nonneg ht.le _)
  have hTailν (r : ℝ) (hr : 0 < r) : ν (Ioi r) ≤ ENNReal.ofReal (m*r^(-κ)) := by
    rw [Measure.map_apply hU measurableSet_Ioi]
    apply (measure_mono_ae (μ := ρ) (s := U ⁻¹' Ioi r) (t := {x | r/t < X x}) ?_).trans
    · have hh := hTail (r/t) (div_pos hr ht)
      rw [Real.div_rpow hr.le ht.le, Real.rpow_neg ht.le, div_inv_eq_mul] at hh
      simpa only [m, mul_assoc, mul_comm (r^(-κ)) (t^κ)] using hh
    · filter_upwards [hle] with x hx hx'
      exact (div_lt_iff₀ ht).2 ((mem_Ioi.mp hx').trans_le hx |>.trans_eq (mul_comm _ _))
  let a : ℝ → ℝ := fun x => (min x 1)^q
  let b : ℝ → ℝ := fun x => (if 1 < x then x else 0)^p
  have haM : Measurable a := (measurable_id.min measurable_const).pow_const _
  have hbM : Measurable b :=
    ((measurable_id.ite measurableSet_Ioi measurable_const : Measurable (fun x : ℝ => if 1<x then x else 0))).pow_const _
  have ha : (∫⁻ x, ENNReal.ofReal (a (U x)) ∂ρ) ≤ ENNReal.ofReal (m*q/(q-κ)) := by
    have h := ExcursionForcingBound.cap_bound ν hnν (hp.trans hpk) hkq hm0 hTailν
    rwa [lintegral_map haM.ennreal_ofReal hU] at h
  have hb : (∫⁻ x, ENNReal.ofReal (b (U x)) ∂ρ) ≤ ENNReal.ofReal (m*(1+p/(κ-p))) := by
    have h := ExcursionForcingBound.high_bound ν hp hpk hm0 hTailν
    rwa [lintegral_map hbM.ennreal_ofReal hU] at h
  have haN : ∀ᵐ x ∂ρ, 0 ≤ a (U x) := hn.mono fun x hx =>
    Real.rpow_nonneg (le_min hx zero_le_one) _
  have hbN : ∀ᵐ x ∂ρ, 0 ≤ b (U x) := ae_of_all _ fun x => by
    apply Real.rpow_nonneg
    split_ifs with h
    · exact zero_le_one.trans h.le
    · exact le_rfl
  have haI : Integrable (a ∘ U) ρ :=
    ⟨(haM.comp hU).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal haN).2 (ha.trans_lt ENNReal.ofReal_lt_top)⟩
  have hbI : Integrable (b ∘ U) ρ :=
    ⟨(hbM.comp hU).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hbN).2 (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨haI.add hbI, ?_⟩
  change (∫ x, (a ∘ U) x + (b ∘ U) x ∂ρ) ≤ _
  rw [integral_add haI hbI]
  simp only [Function.comp_apply]
  rw [integral_eq_lintegral_of_nonneg_ae haN (haM.comp hU).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hbN (hbM.comp hU).aestronglyMeasurable]
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have hqκ : 0 < q-κ := sub_pos.mpr hkq
  have hκp : 0 < κ-p := sub_pos.mpr hpk
  have hq0 : 0 < q := hp.trans (hpk.trans hkq)
  rw [ENNReal.toReal_ofReal (by positivity)] at h1 h2
  change ((∫⁻ x, ENNReal.ofReal (a (U x)) ∂ρ).toReal +
    (∫⁻ x, ENNReal.ofReal (b (U x)) ∂ρ).toReal) ≤ _
  calc
    _ ≤ m*q/(q-κ) + m*(1+p/(κ-p)) := add_le_add h1 h2
    _ = _ := by dsimp [m]; ring

theorem transfer_log_limit_abs (F G : ℝ → ℝ) {k L K : ℝ}
    (hF : Tendsto (fun t => F t/(t^k * Real.log t⁻¹)) (𝓝[>] 0) (𝓝 L))
    (hhi : ∀ᶠ t in 𝓝[>] (0:ℝ), |F t - G t| ≤ K*t^k) :
    Tendsto (fun t => G t/(t^k * Real.log t⁻¹)) (𝓝[>] (0:ℝ)) (𝓝 L) := by
  have hz : Tendsto (fun t : ℝ => (Real.log t⁻¹)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))
  have he : Tendsto (fun t : ℝ => K * (Real.log t⁻¹)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hz.const_mul K
  have ht : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t h₀ h₁
    exact ⟨h₀,h₁⟩
  have hlow := hF.sub he
  have hupp := hF.add he
  rw [sub_zero] at hlow
  rw [add_zero] at hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [ht,hhi] with t htt h
    have ha := Real.rpow_pos_of_pos htt.1 k
    have hb : 0 < Real.log t⁻¹ := Real.log_pos ((one_lt_inv₀ htt.1).2 htt.2)
    have hK : K * (Real.log t⁻¹)⁻¹ = (K*t^k)/(t^k * Real.log t⁻¹) := by
      field_simp
    change F t / (t^k * Real.log t⁻¹) - K * (Real.log t⁻¹)⁻¹ ≤ _
    rw [hK, ← sub_div]
    apply (div_le_div_iff_of_pos_right (mul_pos ha hb)).2
    linarith [le_trans (le_abs_self (F t-G t)) h]
  · filter_upwards [ht,hhi] with t htt h
    have ha := Real.rpow_pos_of_pos htt.1 k
    have hb : 0 < Real.log t⁻¹ := Real.log_pos ((one_lt_inv₀ htt.1).2 htt.2)
    have hK : K * (Real.log t⁻¹)⁻¹ = (K*t^k)/(t^k * Real.log t⁻¹) := by
      field_simp
    change _ ≤ F t / (t^k * Real.log t⁻¹) + K * (Real.log t⁻¹)⁻¹
    rw [hK, ← add_div]
    apply (div_le_div_iff_of_pos_right (mul_pos ha hb)).2
    linarith [le_trans (neg_le_abs (F t-G t)) h]

theorem scaled_error {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (X U W : Ω → ℝ) (hU : Measurable U) (hW : Measurable W)
    {t p q κ K M : ℝ} (ht : 0<t) (hp : 0<p) (hpk : p<κ) (hkq : κ<q)
    (hK : 0≤K) (hM : 0≤M) (hn : ∀ᵐ x ∂ρ, 0≤U x) (hle : ∀ᵐ x ∂ρ, U x≤t*X x)
    (hTail : ∀ r>0, ρ {x | r<X x} ≤ ENNReal.ofReal (K*r^(-κ)))
    (herr : ∀ᵐ x ∂ρ, |W x| ≤ M*((min (U x) 1)^q + (if 1 < U x then U x else 0)^p)) :
    Integrable W ρ ∧ |∫ x, W x ∂ρ| ≤ (M*(K*(q/(q-κ)+1+p/(κ-p))))*t^κ := by
  obtain ⟨hI,hB⟩ := integrated_small_large ρ X U hU ht hp hpk hkq hK hn hle hTail
  let E := fun x => (min (U x) 1)^q + (if 1 < U x then U x else 0)^p
  change Integrable E ρ at hI
  change (∫ x, E x ∂ρ) ≤ _ at hB
  have hI' := hI.const_mul M
  have hWI : Integrable W ρ := by
    apply hI'.mono' hW.aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using herr
  refine ⟨hWI, ?_⟩
  simp only [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, ‖W x‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, M * E x ∂ρ := integral_mono_ae hWI.norm hI'
      (by filter_upwards [herr] with x hx; simpa only [Real.norm_eq_abs,E] using hx)
    _ = M * ∫ x, E x ∂ρ := integral_const_mul M E
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hB hM

theorem actual_residual_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i))
    (ha : ∀ i x, 0 ≤ A i x) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {n : ℕ}
    (hki : Integrable (fun x => (A 0 x)^((n+1:ℕ):ℝ)) μ)
    (hroot : (∫ x, (A 0 x)^((n+1:ℕ):ℝ) ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c))
    (R : ℝ → ℝ → ℝ) (mR : ∀ t, Measurable (R t)) (a : ℝ → ℝ) {a0 M : ℝ} (hM : 0 ≤ M)
    (hA0 : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 a0))
    (hnear : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ Icc (0:ℝ) 1,
      |R t y - a t * y^(n+1)| ≤ M*y^(n+2))
    (hfar : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y > 1, |R t y| ≤ M*(1+y^n+Real.log (1+y))) :
    let k : ℝ := ((n+1:ℕ):ℝ)
    let Δ := ∫ x, ExcursionIncrement.inc k (ExcursionPerpetuityAtRoot.perpetuity A x-1) ∂μ
    let L := fun x => (A 0 x)^k * Real.log (A 0 x)
    Tendsto (fun t => (∫ x, R t (ExcursionManuscriptCoupling.stationaryY A t x) ∂μ) /
      (t^k*Real.log t⁻¹)) (𝓝[>] 0)
      (𝓝 (a0 * (k * (if Integrable L μ then Δ / (k * ∫ x, L x ∂μ) else 0)))) := by
  classical
  dsimp only
  let k : ℝ := ((n+1:ℕ):ℝ)
  let p : ℝ := (n:ℝ)+1/2
  let q : ℝ := ((n+2:ℕ):ℝ)
  have hp : 0 < p := by dsimp [p]; positivity
  have hpk : p < k := by dsimp [p,k]; push_cast; linarith
  have hkq : k < q := by dsimp [k,q]; push_cast; norm_num
  have hk := hp.trans hpk
  open ExcursionManuscriptCoupling ExcursionNonlinearStationary in
  obtain ⟨_,_,hinputs⟩ := actual_scalar_inputs μ A hA ha hi hd hnot hk hp hpk hki hroot
  open ExcursionManuscriptCoupling ExcursionNonlinearStationary in
  obtain ⟨K,hK,hTail⟩ := actual_tail_uniform μ A hA ha hi hd hnot hk hki hroot hna
  open ExcursionManuscriptCoupling in
  have heTail : ∀ r > 0, μ {x | r < tailX A x} ≤ ENNReal.ofReal (K*r^(-k)) := by
    intro r hr
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.rpow_neg hr.le,div_eq_mul_inv] using hTail r hr
  open ExcursionManuscriptCoupling in
  let F := fun t : ℝ => a t * ∫ x, (min (stationaryY A t x) 1)^(n+1) ∂μ
  open ExcursionManuscriptCoupling in
  let G := fun t : ℝ => ∫ x, R t (stationaryY A t x) ∂μ
  have hF := hA0.mul (ExcursionActualIntegerCap.actual_cap_limit μ A hA ha hi hd hnot
    (Nat.succ_pos n) hki hroot hna)
  simp only [← mul_div_assoc] at hF
  let bound : ℝ := M*(2+(2:ℝ)^p/p)+(|a0|+1)+M
  have hbound : 0 ≤ bound := by dsimp [bound]; positivity
  apply transfer_log_limit_abs F G hF (K := bound * (K*(q/(q-k)+1+p/(k-p))))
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
  obtain ⟨iW,hW⟩ := scaled_error μ (ExcursionManuscriptCoupling.tailX A) U W mU mW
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

theorem actual_root_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i))
    (ha : ∀ i x, 0 ≤ A i x) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (hI : Integrable (A 0) μ)
    (hroot : (∫ x, A 0 x ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c)) :
    let L := fun x => A 0 x * Real.log (A 0 x)
    Tendsto (fun t => (∫ x, Real.log (1+ExcursionManuscriptCoupling.stationaryY A t x) ∂μ) /
      (t*Real.log t⁻¹)) (𝓝[>] 0)
      (𝓝 (if Integrable L μ then 1 / (∫ x, L x ∂μ) else 0)) := by
  let R : ℝ → ℝ → ℝ := fun _ y => Real.log (1+y)
  have hm : ∀ t, Measurable (R t) := fun _ =>
    Real.measurable_log.comp (measurable_const.add measurable_id)
  have hI' : Integrable (fun x => (A 0 x)^((0+1:ℕ):ℝ)) μ := by simpa using hI
  have hr' : (∫ x, (A 0 x)^((0+1:ℕ):ℝ) ∂μ) = 1 := by simpa using hroot
  have hnear : ∀ y ∈ Icc (0:ℝ) 1, |Real.log (1+y)-1*y^(0+1:ℕ)| ≤ 1*y^(0+2:ℕ) := by
    intro y hy
    have hz : 0 < 1+y := by linarith [hy.1]
    have hupper := Real.log_le_sub_one_of_pos hz
    have hlower := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
    rw [Real.log_inv] at hlower
    have hEq : 1-(1+y)⁻¹ = y/(1+y) := by field_simp; ring
    have hlower' : y/(1+y) ≤ Real.log (1+y) := by rw [← hEq]; linarith
    have hdiff : y-y/(1+y) ≤ y^2 := by
      rw [sub_le_iff_le_add,← sub_le_iff_le_add']
      apply (le_div_iff₀ hz).2
      nlinarith [pow_nonneg hy.1 3]
    simp only [zero_add, pow_one, one_mul]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hfar : ∀ y > 1, |Real.log (1+y)| ≤ 1*(1+y^0+Real.log (1+y)) := by
    intro y hy
    have hp : 0 ≤ Real.log (1+y) := Real.log_nonneg (by linarith)
    simp [abs_of_nonneg hp]
  have h := actual_residual_limit μ A hA ha hi hd hnot hI' hr' hna R hm
    (fun _ => 1) (a0 := 1) (M := 1) zero_le_one tendsto_const_nhds
    (.of_forall (fun _ => hnear)) (.of_forall (fun _ => hfar))
  simpa [R,ExcursionIncrement.inc] using h


end
end ExcursionIntegerResidual
