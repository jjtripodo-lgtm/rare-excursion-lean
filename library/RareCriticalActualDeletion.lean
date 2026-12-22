module

public import RareIidCriticalWordInnovation
public import RareCriticalRawSplit
public import RareHeavyRawSplit

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators
noncomputable section
namespace RareCriticalActualDeletion
open RareRawDeletionLaw RareRawBlock RareRawStationaryBlock RareHeavyWordBounds
open RareBlockCharacteristic RareHeavyWordJoin RareHeavyRawSplit ExcursionPerpetuityAtRoot

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

-- Bounded elaboration budget for the actual original-law analytic join.
set_option maxHeartbeats 800000 in
theorem normalized_critical_increment
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hi : iIndepFun A μ) (hne : ¬ A 0 =ᵐ[μ] fun _ => (1:ℝ))
    {q H : ℝ} (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (hIA : ∀ n, Integrable (A n) μ)
    (hkI : Integrable (fun w => (A 0 w)^(2:ℝ)) μ) (hroot : (∫ w, (A 0 w)^(2:ℝ) ∂μ)=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂μ,
      0 < A 0 w → Real.log (A 0 w) ∈ AddSubgroup.zmultiples b))
    (hm : Integrable (fun w => (A 0 w)^(2:ℝ)*Real.log (A 0 w)) μ)
    (u h : J → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H)
    (N : ℝ → ℕ) (hN : Tendsto N (𝓝[>] (0:ℝ)) atTop)
    (hNB : ∀ᶠ a in 𝓝[>] (0:ℝ), N a ≤ RareBlockBudgets.block a) :
    let c := (1-q)/q
    let X := fun w => perpetuity A w-1
    let Δ := ∫ w, ExcursionIncrement.inc 2 (X w) ∂μ
    let M := ∫ w, (A 0 w)^(2:ℝ)*Real.log (A 0 w) ∂μ
    let U := fun (a : ℝ) n => ∫ w, test u h (a*block c 0 n (fun j => A j w)) ∂μ
    Tendsto (fun a : ℝ => (RareCriticalInnovation.ρ a)⁻¹ • (U a (N a+1)-U a (N a)))
      (𝓝[>] (0:ℝ))
      (𝓝 (((c^(2:ℝ)*Δ^2)/(2*M)) • test₂ u h 0)) := by
  dsimp only
  have hk : (0:ℝ)<2 := by norm_num
  have hk1 : (1:ℝ)<2 := by norm_num
  let c := (1-q)/q
  have hc : 0<c := div_pos (by linarith) hq0
  let X (w : Ω) := perpetuity A w-1
  let Xp (w : Ω) := max 0 (X w)
  let Z0 (w : Ω) := Z c 0 (fun j => A j w)
  have hZdef (w : Ω) : Z0 w = c*X w := by
    simp [Z0,Z,X,perpetuity]
  let T0 (a : ℝ) (v : Ω) := T (fun j => A j v) (N a)
  let Tp (a : ℝ) (v : Ω) := min (T0 a v) (Xp v)
  let b (a : ℝ) (v : Ω) := a*R c (fun j => A j v) (N a)
  have hEq (n : ℕ) : (∫ w, A n w ∂μ)=q := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hn n)) (hA n).aestronglyMeasurable,
      hqM,ENNReal.toReal_ofReal hq0.le]
  have hqE : ENNReal.ofReal q < 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 hq1
  have mz : Measurable Z0 := (measurable_Z c 0).comp (Measurable.of_eval hA)
  have hI := single_visit_mean_one A hA hi hn q hq0 hq1 hqM 0
  have hz : (∫ w, (Z0 w-1) ∂μ)=0 := by
    rw [integral_sub hI.1 (integrable_const 1),hI.2]
    simp
  have hTdef (a : ℝ) (v : Ω) : T0 a v = partialSum A (N a+1) v-1 :=
    T_eq_partialSum _ _
  have hp : ∀ᵐ w ∂μ, Tendsto (fun n => partialSum A n w) atTop (𝓝 (perpetuity A w)) :=
    prefix_ae_tendsto A hA hn hi hd hne hk hkI hroot
  have hsmono (w : Ω) : Monotone (fun n => partialSum A n w) := by
    intro i j hij
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
      (fun r _ _ => Finset.prod_nonneg fun l _ => hn l w)
  have hp_le : ∀ᵐ w ∂μ, ∀ n, partialSum A n w ≤ perpetuity A w :=
    hp.mono fun w hw n => ge_of_tendsto hw (eventually_atTop.2 ⟨n, fun j hj => hsmono w hj⟩)
  have hx0 : ∀ᵐ w ∂μ, 0≤X w := hp_le.mono fun w hw => by
    have h := hw 1
    simpa [X,partialSum] using sub_nonneg.mpr h
  have hZ0 : ∀ᵐ w ∂μ, 0≤Z0 w := hx0.mono fun w hw => by rw [hZdef]; exact mul_nonneg hc.le hw
  have hG : ∀ w, 0≤Xp w := fun _ => le_max_left ..
  have hXp : Xp =ᵐ[μ] X := hx0.mono fun _ hw => max_eq_right hw
  have hIX : Integrable X μ := by
    have hm' := ExcursionAffine.stationary_lower_moment A hA hn hi hd hne zero_lt_one hk1 hkI hroot
    simpa only [Real.rpow_one] using hm'.1
  have hIXp : Integrable Xp μ := hIX.congr hXp.symm
  have hT00 (a : ℝ) (v : Ω) : 0≤T0 a v := by
    rw [hTdef]
    exact sub_nonneg.mpr ((by simp [partialSum] : (1:ℝ)=partialSum A 1 v).le.trans
      (hsmono v (Nat.succ_le_succ (Nat.zero_le _))))
  have hTpeq : ∀ᵐ v ∂μ, ∀ a, Tp a v = T0 a v := by
    filter_upwards [hp_le,hXp] with v hv hX a
    have hh := hv (N a+1)
    change min (T0 a v) (Xp v)=T0 a v
    rw [hX,min_eq_left (by rw [hTdef]; exact sub_le_sub_right hh _)]
  have mT (a : ℝ) : Measurable (T0 a) := by
    rw [show T0 a = fun v => partialSum A (N a+1) v-1 from funext (hTdef a)]
    exact (ExcursionAffine.measurable_partialSum A hA (N a+1)).sub_const 1
  have hIT (a : ℝ) : Integrable (Tp a) μ := by
    have mXp : Measurable Xp :=
      measurable_const.max ((ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval hA)).sub_const 1)
    apply hIXp.mono' ((mT a).min mXp).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (le_min (hT00 a v) (hG v))]
    exact min_le_right ..
  have mb (a : ℝ) : Measurable (b a) := by
    have mF (i : ℕ) : Measurable (fun w => forward c (fun j => A j w) 0 i) := by
      induction i with
      | zero => exact measurable_const
      | succ i ih => exact (hA i).mul (ih.const_add c)
    exact (Finset.measurable_sum _ fun i _ => (mF (i+1)).sub_const 1).const_mul a
  have hIb : ∀ᶠ a in 𝓝[>] (0:ℝ), Integrable (b a) μ := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a ha
    exact (integrable_norm_iff (mb a).aestronglyMeasurable).1
      (by simpa [Real.norm_eq_abs,b] using
        (centered_word_bound μ A hA hn hi hq0 hq1 hIA hEq (N a) (le_of_lt ha)).2.1)
  let ell := -1/(2*(1+H))
  have he : ell<0 := by dsimp [ell]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  obtain ⟨hfloor,hsmall⟩ := centered_word_schedule μ A hA hn hi hq0 hq1 hIA hEq N hNB
    (d := ell/2) (by linarith)
  have hfloor' : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ v, ell≤b a v-a := by
    have hh' : ∀ᶠ a in 𝓝[>] (0:ℝ), a < -ell/2 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [hfloor,hh'] with a ha hlt v
    have hh := ha v
    change ell/2≤b a v at hh
    linarith
  obtain ⟨hTail,K,hK,hKB⟩ := ExcursionRenewalEquation.iid_power_tail_and_uniform_bound
    A hA hn hi hd hne hk hkI hroot hna
  have hKB' (x : ℝ) (hx : 0<x) : (μ {w | x < Z0 w}).toReal≤(K*c^(2:ℝ))*x^(-(2:ℝ)) := by
    have heq : {w | x < Z0 w} = {w | x/c < X w} := by
      ext w
      change x < Z0 w ↔ x/c < X w
      rw [hZdef,div_lt_iff₀ hc,mul_comm c]
    rw [heq]
    exact (hKB (x/c) (div_pos hx hc)).trans_eq
      (by rw [Real.div_rpow hx.le hc.le,Real.rpow_neg hx.le,div_div_eq_mul_div,div_eq_mul_inv])
  let g := test u h
  let g₁ := test₁ u h
  have mphase : Measurable (phase u h) := by
    unfold phase
    exact Finset.measurable_sum _ fun j _ => (Real.measurable_log.comp
      ((measurable_const.mul measurable_id).const_add 1)).const_mul (u j)
  have mphase' : Measurable (phase₁ u h) := by
    unfold phase₁
    exact Finset.measurable_sum _ fun j _ => measurable_const.div
      ((measurable_const.mul measurable_id).const_add 1)
  have mosc : Measurable (osc u h) := by unfold osc; fun_prop
  have mg : Measurable g := by change Measurable (test u h); unfold test; fun_prop
  have mg₁ : Measurable g₁ := by change Measurable (test₁ u h); unfold test₁; fun_prop
  have hGrowth (x : ℝ) : ‖g x‖≤2+|phase₁ u h 0| *|x| := by
    unfold g test
    calc
      _ ≤ ‖osc u h x-1‖ + ‖Complex.I * ((x*phase₁ u h 0 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by
        have h := norm_sub_le (osc u h x) (1:ℂ)
        rw [osc_norm_one,norm_one] at h
        rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,mul_comm |x|]
        linarith
  have hz1 := (gaussian_coefficient u h).2.1
  obtain ⟨C,hC,hCD⟩ := valid_halfline u h hH hh
  let Δ := ∫ w, ExcursionIncrement.inc 2 (X w) ∂μ
  let M := ∫ w, (A 0 w)^(2:ℝ)*Real.log (A 0 w) ∂μ
  let η := c^(2:ℝ)*(Δ/(2*M))
  let L : ℂ := ((c^(2:ℝ)*Δ^2)/(2*M)) • test₂ u h 0
  have htail' : Tendsto (fun x : ℝ => x^(2:ℝ)*(μ {w | x < Z0 w}).toReal) atTop (𝓝 η) := by
    dsimp only at hTail
    rw [ite_eq_left hm] at hTail
    have hh := (hTail.comp (show Tendsto (fun x : ℝ => x/c) atTop atTop from
      by simpa [div_eq_mul_inv,mul_comm] using (tendsto_id.const_mul_atTop (inv_pos.mpr hc)))).const_mul (c^(2:ℝ))
    refine hh.congr' (eventually_atTop.2 ⟨1, fun x hx => ?_⟩)
    have hx' : 0 < x := by linarith
    have heq : {w | x < Z0 w} = {w | x/c < X w} := by
      ext w
      change x < Z0 w ↔ x/c < X w
      rw [hZdef,div_lt_iff₀ hc,mul_comm c]
    change c^(2:ℝ)*((x/c)^(2:ℝ)*(μ {w | x/c < X w}).toReal) =
      x^(2:ℝ)*(μ {w | x < Z0 w}).toReal
    rw [heq,←mul_assoc,←Real.mul_rpow hc.le (div_nonneg hx'.le hc.le),mul_comm c,div_mul_cancel₀ x hc.ne']
  have hUn := RareScaleContinuation.iid_critical_word_innovation μ A hA hn hd hi hne hc hkI hroot hna hm u h hH hh N hN
  have hUn' : Tendsto (fun a : ℝ => ∫ v, (RareCriticalInnovation.ρ a)⁻¹ • (∫ w,
      uncentred g a (Z0 w) (Tp a v) ∂μ) ∂μ) (𝓝[>] (0:ℝ)) (𝓝 L) := by
    apply hUn.congr
    intro a
    apply integral_congr_ae
    filter_upwards [hTpeq] with v hv
    rw [hv a,hTdef]
    apply congrArg (fun z : ℂ => (RareCriticalInnovation.ρ a)⁻¹ • z)
    apply integral_congr_ae
    exact ae_of_all _ fun w => by simp [uncentred,hZdef,g,X]
  have hRaw := raw_of_uncentred_limit_critical μ μ (mul_nonneg hK.le (Real.rpow_nonneg hc.le _))
    hC he Z0 mz hZ0 hI.1 hz htail' hKB' Xp hG hIXp Tp b mb hIb (Eventually.of_forall hIT)
    (fun a v => ⟨le_min (hT00 a v) (hG v),min_le_right ..⟩) hfloor' hsmall g g₁
    (test₂ u h) (test₃ u h) mg mg₁ hGrowth hz1
    (fun x hx => (hCD x hx).1) (fun x hx => (hCD x hx).2.1) (fun x hx => (hCD x hx).2.2.1)
    (fun x hx => (hCD x hx).2.2.2.1) (fun x hx => (hCD x hx).2.2.2.2.1) (fun x hx => (hCD x hx).2.2.2.2.2)
    L hUn'
  refine hRaw.congr ?_
  intro a
  rw [integral_smul]
  apply congrArg (fun z : ℂ => (RareCriticalInnovation.ρ a)⁻¹ • z)
  have hIobs (j : ℕ) : Integrable (fun w => g (a*block c 0 j (fun i => A i w))) μ := by
    have hiB : Integrable (fun w => a*block c 0 j (fun i => A i w)) μ := by
      unfold block
      apply Integrable.const_mul
      exact integrable_finsetSum _ (fun i _ =>
        (single_visit_mean_one A hA hi hn q hq0 hq1 hqM (0+i)).1.sub (integrable_const 1))
    apply ((integrable_const (2:ℝ)).add (hiB.norm.const_mul |phase₁ u h 0|)).mono'
      (mg.comp_aemeasurable hiB.aemeasurable).aestronglyMeasurable
    exact ae_of_all _ fun w => by simpa only [Real.norm_eq_abs,Function.comp_apply,Pi.add_apply] using hGrowth (a*block c 0 j (fun i => A i w))
  rw [actual_increment_expectation μ A hA hi hd hn (ENNReal.ofReal q) hqE hqM (N a) a c g mg hIobs]
  apply integral_congr_ae
  filter_upwards [hTpeq] with v hv
  rw [hv a]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by simp only [raw,b,T0,Z0]

end RareCriticalActualDeletion
end
