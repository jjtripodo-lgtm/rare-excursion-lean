module

public import RareCriticalMovingContinuation
public import ExcursionGoldieOriginalLaw
public import ExcursionAffineDistribution

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace RareScaleContinuation

open ProbabilityTheory ExcursionPerpetuityAtRoot RareBlockCharacteristic
variable {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]

-- Bounded budget for the exact original-law coefficient assembly.
set_option maxHeartbeats 600000 in
/-- Critical Gaussian innovation limit in the original iid law. The independent initial
perpetuity and future word are integrated as two separate copies of that law. -/
theorem iid_critical_word_innovation
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hi : iIndepFun A μ) (hne : ¬ A 0 =ᵐ[μ] fun _ => (1:ℝ))
    {c H : ℝ} (hc : 0<c)
    (hkI : Integrable (fun w => (A 0 w)^(2:ℝ)) μ) (hroot : (∫ w, (A 0 w)^(2:ℝ) ∂μ)=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂μ,
      0 < A 0 w → Real.log (A 0 w) ∈ AddSubgroup.zmultiples b))
    (hm : Integrable (fun w => (A 0 w)^(2:ℝ)*Real.log (A 0 w)) μ)
    (u h : J → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H)
    (N : ℝ → ℕ) (hN : Tendsto N (𝓝[>] (0:ℝ)) atTop) :
    let X := fun w => perpetuity A w - 1
    let Δ := ∫ w, ExcursionIncrement.inc 2 (X w) ∂μ
    let M := ∫ w, (A 0 w)^(2:ℝ)*Real.log (A 0 w) ∂μ
    let W := fun a v => partialSum A (N a+1) v - 1
    Tendsto (fun a : ℝ => ∫ v, (RareCriticalInnovation.ρ a)⁻¹ • (∫ w,
       (test u h ((1+W a v)*(a*(c*X w)))-test u h (W a v*(a*(c*X w)))) ∂μ) ∂μ)
      (𝓝[>] (0:ℝ))
      (𝓝 (((c^(2:ℝ)*Δ^2)/(2*M)) • test₂ u h 0)) := by
  dsimp only
  have hk : (0:ℝ)<2 := by norm_num
  have hk1 : (1:ℝ)<2 := by norm_num
  let X (w : Ω) := perpetuity A w-1
  let Δ := ∫ w, ExcursionIncrement.inc 2 (X w) ∂μ
  let M := ∫ w, (A 0 w)^(2:ℝ)*Real.log (A 0 w) ∂μ
  let S (n : ℕ) (w : Ω) := partialSum A (n+1) w-1
  let Xp (w : Ω) := max 0 (X w)
  let T (a : ℝ) (w : Ω) := min (S (N a) w) (Xp w)
  have mp : Measurable (perpetuity A) :=
    ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval hA)
  have mX : Measurable X := mp.sub_const _
  have mS (n : ℕ) : Measurable (S n) :=
    (ExcursionAffine.measurable_partialSum A hA (n+1)).sub_const _
  have hsmono (w : Ω) : Monotone (fun n => S n w) := by
    intro i j hij
    apply sub_le_sub_right
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hij))
      (fun r _ _ => Finset.prod_nonneg fun q _ => hn q w)
  have hS0 (n : ℕ) (w : Ω) : 0 ≤ S n w := by
    have hh0 : S 0 w = 0 := by simp [S,partialSum]
    rw [← hh0]
    exact hsmono w (Nat.zero_le n)
  have hSa : ∀ᵐ w ∂μ, Tendsto (fun n => S n w) atTop (𝓝 (X w)) := by
    filter_upwards [prefix_ae_tendsto A hA hn hi hd hne hk hkI hroot] with w hw
    exact ((hw.comp (show Tendsto (fun n : ℕ => n+1) atTop atTop from
      tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)).sub_const 1)
  have hsle : ∀ᵐ w ∂μ, ∀ n, S n w ≤ X w := hSa.mono fun w hw n =>
    ge_of_tendsto hw (eventually_atTop.2 ⟨n, fun j hj => hsmono w hj⟩)
  have hz : ∀ᵐ w ∂μ, 0 ≤ X w := hsle.mono fun w hw => (hS0 0 w).trans (hw 0)
  have hXp : Xp =ᵐ[μ] X := hz.mono fun _ hw => max_eq_right hw
  have hTp : ∀ᵐ w ∂μ, ∀ a, T a w = S (N a) w := by
    filter_upwards [hsle,hXp] with w hw hxx a
    change min (S (N a) w) (Xp w) = S (N a) w
    rw [hxx,min_eq_left (hw _)]
  have hhT : ∀ᵐ w ∂μ, Tendsto (fun a => T a w) (𝓝[>] (0:ℝ)) (𝓝 (Xp w)) := by
    filter_upwards [hSa,hTp,hXp] with w hw ht hx
    rw [hx]
    exact (hw.comp hN).congr (fun a => (ht a).symm)
  have hI := ExcursionAffine.stationary_lower_moment A hA hn hi hd hne zero_lt_one hk1 hkI hroot
  have hiX : Integrable X μ := by simpa only [Real.rpow_one] using hI.1
  have hiXp : Integrable (fun w => 1+Xp w) μ :=
    (integrable_const (1:ℝ)).add (hiX.congr hXp.symm)
  obtain ⟨htail,K,hK,hbound⟩ := ExcursionRenewalEquation.iid_power_tail_and_uniform_bound
    A hA hn hi hd hne hk hkI hroot hna
  dsimp only at htail
  rw [ite_eq_left hm] at htail
  let η := c^(2:ℝ)*(Δ/(2*M))
  have scaled (x : ℝ) (hx : 0<x) :
      x^(2:ℝ)*(μ {w | x < c*X w}).toReal =
      c^(2:ℝ)*((x/c)^(2:ℝ)*(μ {w | x/c < X w}).toReal) := by
    have he : {w | x < c*X w} = {w | x/c < X w} := by
      ext w
      change x < c*X w ↔ x/c < X w
      rw [div_lt_iff₀ hc,mul_comm c]
    rw [he,←mul_assoc,← Real.mul_rpow hc.le (div_nonneg hx.le hc.le)]
    rw [mul_comm c,div_mul_cancel₀ x hc.ne']
  have htail' : Tendsto (fun x : ℝ => x^(2:ℝ)*(μ {w | x < c*X w}).toReal) atTop (𝓝 η) := by
    have hh := (htail.comp (show Tendsto (fun x : ℝ => x/c) atTop atTop from
      by simpa [div_eq_mul_inv,mul_comm] using (tendsto_id.const_mul_atTop (inv_pos.mpr hc)))).const_mul (c^(2:ℝ))
    exact hh.congr' (eventually_atTop.2 ⟨1, fun x hx => (scaled x (by linarith)).symm⟩)
  have hbound' (x : ℝ) (hx : 0<x) : (μ {w | x < c*X w}).toReal ≤ (K*c^(2:ℝ))*x^(-(2:ℝ)) := by
    have h := hbound (x/c) (div_pos hx hc)
    have he : {w | x < c*X w} = {w | x/c < X w} := by
      ext w; change x < c*X w ↔ x/c < X w
      rw [div_lt_iff₀ hc,mul_comm c]
    rw [he]
    exact h.trans_eq (by rw [Real.div_rpow hx.le hc.le,Real.rpow_neg hx.le,div_div_eq_mul_div,div_eq_mul_inv])
  have hmoving := critical_test_moving_continuation (mul_nonneg hK.le (Real.rpow_nonneg hc.le _))
    μ μ (fun w => c*X w) (mX.const_mul c) (hz.mono fun _ hw => mul_nonneg hc.le hw)
    htail' hbound' u h hH hh T Xp (fun a => (mS _).min (measurable_const.max mX)) hiXp
    (fun a w => ⟨le_min (hS0 _ _) (le_max_left ..), min_le_right ..⟩) hhT
  convert hmoving using 1
  · funext a
    apply integral_congr_ae
    filter_upwards [hTp] with v hv
    rw [hv a]
  · congr 1
    let L : ℂ := test₂ u h 0
    have hEq : (fun v => (η*(1+2*Xp v)) • L) =ᵐ[μ]
        (fun v => ExcursionIncrement.inc 2 (X v) • (η • L)) := by
      filter_upwards [hXp] with v hv
      rw [hv,smul_smul]
      apply congrArg (fun r : ℝ => r • L)
      unfold ExcursionIncrement.inc
      rw [Real.rpow_two,Real.rpow_two]
      ring
    change (c^(2:ℝ)*Δ^2/(2*M)) • L = ∫ v, (η*(1+2*Xp v)) • L ∂μ
    rw [integral_congr_ae hEq, integral_smul_const, smul_smul]
    change _ = (Δ*η) • L
    apply congrArg (fun r : ℝ => r • L)
    dsimp only [η]
    by_cases hM : M = 0
    · simp [hM]
    · field_simp

end RareScaleContinuation

end
