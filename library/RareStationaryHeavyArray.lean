module

public import RareStationaryCharacteristicProduct

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators
noncomputable section
namespace RareStationaryCharacteristicProduct
open RareRawStationaryBlock RareBlockCharacteristic ExcursionPerpetuityAtRoot
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

theorem osc_block_eq_one_add_test
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0≤A n w) (hi : iIndepFun A μ)
    {q : ℝ} (hq0 : 0<q) (hq1 : q<1)
    (hM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (u h : J → ℝ) (a : ℝ) (d : ℕ) :
    let c := (1-q)/q
    let x (w : Ω) := a*block c 0 d (fun j => A j w)
    (∫ w, osc u h (x w) ∂μ) = 1+∫ w, test u h (x w) ∂μ := by
  dsimp only
  let c := (1-q)/q
  let x (w : Ω) := a*block c 0 d (fun j => A j w)
  have hvisit (i : ℕ) := single_visit_mean_one A hA hi hn q hq0 hq1 hM i
  have hb (i : ℕ) : Integrable (fun w => Z c i (fun j => A j w)-1) μ :=
    (hvisit i).1.sub (integrable_const 1)
  have hmean (i : ℕ) : (∫ w, (Z c i (fun j => A j w)-1) ∂μ)=0 := by
    rw [integral_sub (hvisit i).1 (integrable_const 1),(hvisit i).2]
    simp
  have hB : Integrable (fun w => block c 0 d (fun j => A j w)) μ :=
    integrable_finsetSum _ (fun i _ => hb (0+i))
  have hB0 : (∫ w, block c 0 d (fun j => A j w) ∂μ)=0 := by
    rw [show (fun w => block c 0 d (fun j => A j w)) =
      (fun w => ∑ i ∈ Finset.range d, (Z c i (fun j => A j w)-1)) by simp [block],
      integral_finsetSum _ (fun i _ => hb i)]
    exact Finset.sum_eq_zero (fun i _ => hmean i)
  have ix : Integrable x μ := hB.const_mul _
  have mx : Measurable x := ((measurable_block c 0 d).comp (Measurable.of_eval hA)).const_mul _
  have mO : Measurable (fun w => osc u h (x w)) := by
    unfold osc phase
    exact Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (Finset.measurable_sum _
        (fun j _ => ((mx.const_mul (h j)).const_add 1).log.const_mul (u j)))))
  have iO : Integrable (fun w => osc u h (x w)) μ :=
    (integrable_const (1:ℝ)).mono' mO.aestronglyMeasurable
      (ae_of_all _ fun w => (osc_norm_one u h (x w)).le)
  let K := phase₁ u h 0
  have iL : Integrable (fun w => Complex.I * ((x w*K : ℝ) : ℂ)) μ :=
    (ix.mul_const K).ofReal.const_mul _
  have hL : (∫ w, Complex.I * ((x w*K : ℝ) : ℂ) ∂μ) = 0 := by
    have H : (∫ w, ((x w*K : ℝ) : ℂ) ∂μ) = ((∫ w, x w*K ∂μ):ℝ) :=
      integral_complex_ofReal
    rw [integral_const_mul,H,integral_mul_const]
    simp [x,integral_const_mul,hB0]
  change (∫ w, osc u h (x w) ∂μ) = 1+∫ w, test u h (x w) ∂μ
  have hs : (∫ w, test u h (x w) ∂μ) =
      ((∫ w, osc u h (x w) ∂μ) - (∫ _ : Ω, (1:ℂ) ∂μ)) - 0 :=
    (integral_sub (iO.sub (integrable_const 1)) iL).trans
      (by
        simp only [Pi.sub_apply]
        rw [integral_sub iO (integrable_const 1),hL])
  rw [hs]
  simp

-- Bounded for the statement with all original IID chain parameters.
set_option maxHeartbeats 600000 in
theorem stationary_heavy_product
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hi : iIndepFun A μ) (hne : ¬ A 0 =ᵐ[μ] fun _ => (1:ℝ))
    {k q H : ℝ} (hk1 : 1<k) (hk2 : k<2) (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (hIA : ∀ n, Integrable (A n) μ)
    (hkI : Integrable (fun w => (A 0 w)^k) μ) (hroot : (∫ w, (A 0 w)^k ∂μ)=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂μ,
      0 < A 0 w → Real.log (A 0 w) ∈ AddSubgroup.zmultiples b))
    (hm : Integrable (fun w => (A 0 w)^k*Real.log (A 0 w)) μ)
    (u h : J → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H)
    (n : ℝ → ℕ) {τ : ℝ}
    (hT : Tendsto (fun a => (n a:ℝ)*a^k) (𝓝[>] (0:ℝ)) (𝓝 τ)) :
    let c := (1-q)/q
    let X := fun w => perpetuity A w-1
    let Δ := ∫ w, ExcursionIncrement.inc k (X w) ∂μ
    let M := ∫ w, (A 0 w)^k*Real.log (A 0 w) ∂μ
    let B := RareBlockBudgets.block
    Tendsto (fun a : ℝ => (∫ w, osc u h (a*block c 0 (B a) (fun j => A j w)) ∂μ)^(n a/B a))
      (𝓝[>] (0:ℝ))
      (𝓝 (Complex.exp (τ • (((c^k*Δ^2)/M) • (∫ x in Ioi (0:ℝ), x^(-1-k) • test u h x))))) := by
  dsimp only
  let B := RareBlockBudgets.block
  let c := (1-q)/q
  let X := fun w => perpetuity A w-1
  let Δ := ∫ w, ExcursionIncrement.inc k (X w) ∂μ
  let M := ∫ w, (A 0 w)^k*Real.log (A 0 w) ∂μ
  let C : ℂ := ((c^k*Δ^2)/M) • (∫ x in Ioi (0:ℝ), x^(-1-k) • test u h x)
  let U (a : ℝ) := ∫ w, test u h (a*block c 0 (B a) (fun j => A j w)) ∂μ
  let V (a : ℝ) := (a^(-k) • U a)/(B a:ℂ)
  let D (a : ℝ) := (B a:ℝ)*a^k
  let N (a : ℝ) := n a/B a
  have hB := RareHeavyActualDeletion.manuscript_depth_diverges.eventually (eventually_gt_atTop 0)
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0<a := self_mem_nhdsWithin
  have hD : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ RareBlockBudgets.terminal
    · filter_upwards [hpos] with a ha
      exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg ha.le _)
    · filter_upwards [hpos,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with a ha hlt
      rw [show a*(B a:ℝ)=(B a:ℝ)*a by ring]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ha hlt.le hk1.le)
        (Nat.cast_nonneg _)
  have hN : Tendsto (fun a => (N a:ℝ)*D a) (𝓝[>] (0:ℝ)) (𝓝 τ) := by
    simpa only [N,D,mul_assoc] using complete_blocks n B (fun a => a^k) hD hT
      (hpos.mono fun _ ha => Real.rpow_nonneg ha.le _) hB
  have hV : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 C) :=
    RareHeavyActualDeletion.actual_stationary_block_heavy μ A hA hn hd hi hne hk1 hk2 hq0 hq1 hqM hIA
      hkI hroot hna hm u h hH hh
  have hu : ∀ᶠ a : ℝ in 𝓝[>] 0, D a • V a = U a := by
    filter_upwards [hB,hpos] with a hb ha
    have hc : (B a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have ep : a^k*a^(-k)=1 := by rw [← Real.rpow_add ha,add_neg_cancel,Real.rpow_zero]
    simp only [D,V,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_natCast]
    field_simp
    have e := congrArg Complex.ofReal ep
    push_cast at e
    linear_combination U a * e
  have hchar : ∀ᶠ a : ℝ in 𝓝[>] 0, ‖1+D a • V a‖≤1 := by
    filter_upwards [hu] with a ha
    rw [ha,← osc_block_eq_one_add_test μ A hA hn hi hq0 hq1 hqM u h a (B a)]
    have hnorm := norm_integral_le_of_norm_le
      (μ := μ) (g := fun _ : Ω => (1:ℝ)) (f := fun w =>
        osc u h (a*block c 0 (B a) (fun j => A j w)))
      (integrable_const 1) (ae_of_all _ fun _ => (osc_norm_one u h _).le)
    simpa using hnorm
  refine (characteristic_of_scaled_blocks N D V C τ hD hN hV hchar).congr' ?_
  filter_upwards [hu] with a ha
  rw [ha,← osc_block_eq_one_add_test μ A hA hn hi hq0 hq1 hqM u h a (B a)]
end RareStationaryCharacteristicProduct
