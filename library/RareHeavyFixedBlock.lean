module

public import RareHeavyDerivativeEnvelope
public import RareAffineHeavyComponent
public import RareActualBlockCharacteristic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace RareHeavyFixedBlock

open RareBlockCharacteristic
variable {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]

private theorem primitive {g d : ℝ → ℂ} (hg0 : g 0 = 0)
    (hg : ∀ x ≥ 0, HasDerivAt g (d x) x)
    (hd : ContinuousOn d (Ici 0)) {y : ℝ} (hy : 0 < y) :
    g y = ∫ x in Ioo 0 y, d x := by
  have hsub : uIcc (0:ℝ) y ⊆ Ici 0 := by rw [uIcc_of_le hy.le]; exact fun _ hx => hx.1
  have hint := (hd.mono hsub).intervalIntegrable (μ := volume)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hg x (hsub hx)) hint
  rwa [hg0, sub_zero, intervalIntegral.integral_of_le hy.le, integral_Ioc_eq_integral_Ioo, eq_comm] at h

-- Bounded budget for derivative and scaled integral elaboration.
set_option maxHeartbeats 600000 in
/-- For each fixed right continuation T, the exact complex characteristic
innovation yields both the excursion increment and its Mellin transform.
The random right-tail and the moving block average are not asserted here. -/
theorem actual_test_fixed_continuation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hZ : Measurable Z) (hZ0 : ∀ᵐ w ∂μ, 0 ≤ Z w)
    {k C K T H : ℝ} (hk1 : 1 < k) (hk2 : k < 2) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (ht : Tendsto (fun x : ℝ => x^k * (μ {w | x < Z w}).toReal) atTop (𝓝 C))
    (hB : ∀ x > 0, (μ {w | x < Z w}).toReal ≤ K*x^(-k))
    (u h : J → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H) :
    Tendsto (fun a : ℝ => a^(-k) • ∫ w,
      (test u h ((1+T)*(a*Z w)) - test u h (T*(a*Z w))) ∂μ)
      (𝓝[>] (0:ℝ))
      (𝓝 ((C*k*((1+T)^k-T^k)) •
        ∫ x in Ioi (0:ℝ), x^(-1-k) • test u h x)) := by
  obtain ⟨M,hM,hRange⟩ := valid_halfline u h hH hh
  have ha : -1/(2*(1+H)) ≤ (0:ℝ) := by
    have hpos : 0 ≤ 2*(1+H) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hpos
  have hD (x : ℝ) (hx : 0 ≤ x) := hRange x (ha.trans hx)
  have h₀ := gaussian_coefficient u h
  let g := test u h
  let g' := test₁ u h
  let g'' := test₂ u h
  let s : ℝ := 1+T
  have hs : 0 ≤ s := by dsimp [s]; positivity
  let F (x : ℝ) : ℂ := g (s*x) - g (T*x)
  let D (x : ℝ) : ℂ := s • g' (s*x) - T • g' (T*x)
  let E (x : ℝ) : ℂ := (s*s) • g'' (s*x) - (T*T) • g'' (T*x)
  have mg' : Measurable g' := by
    change Measurable (test₁ u h)
    have mp : Measurable (phase u h) := by
      unfold phase
      exact Finset.measurable_sum _ fun j _ => (Real.measurable_log.comp
        ((measurable_const.mul measurable_id).const_add 1)).const_mul (u j)
    have mp₁ : Measurable (phase₁ u h) := by
      unfold phase₁
      exact Finset.measurable_sum _ fun j _ => measurable_const.div
        ((measurable_const.mul measurable_id).const_add 1)
    have mo : Measurable (osc u h) := by
      unfold osc
      fun_prop
    unfold test₁
    fun_prop
  have mD : Measurable D :=
    ((mg'.comp (measurable_const.mul measurable_id)).const_smul s).sub
      ((mg'.comp (measurable_const.mul measurable_id)).const_smul T)
  have gDeriv (x : ℝ) (hx : 0 ≤ x) : HasDerivAt g (g' x) x := (hD x hx).1
  have g'Deriv (x : ℝ) (hx : 0 ≤ x) : HasDerivAt g' (g'' x) x := (hD x hx).2.1
  have fDeriv (x : ℝ) (hx : 0 ≤ x) : HasDerivAt F (D x) x := by
    change HasDerivAt (g ∘ (s*·) - g ∘ (T*·)) (s • g' (s*x) - T • g' (T*x)) x
    simpa only [mul_one] using (((gDeriv _ (mul_nonneg hs hx)).scomp x ((hasDerivAt_id' x).const_mul s)).sub
      ((gDeriv _ (mul_nonneg hT hx)).scomp x ((hasDerivAt_id' x).const_mul T)))
  have dDeriv (x : ℝ) (hx : 0 ≤ x) : HasDerivAt D (E x) x := by
    change HasDerivAt (s • (g' ∘ (s*·)) - T • (g' ∘ (T*·))) (E x) x
    dsimp only [E]
    simpa only [mul_one,smul_smul] using
      ((((g'Deriv _ (mul_nonneg hs hx)).scomp x ((hasDerivAt_id' x).const_mul s)).const_smul s).sub
       (((g'Deriv _ (mul_nonneg hT hx)).scomp x ((hasDerivAt_id' x).const_mul T)).const_smul T))
  have bd (x : ℝ) (hx : 0 ≤ x) : ‖g' x‖ ≤ M := (hD x hx).2.2.2.1
  have be (x : ℝ) (hx : 0 ≤ x) : ‖g'' x‖ ≤ M := (hD x hx).2.2.2.2.1
  let B := (s+T+s*s+T*T)*M
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have bD (x : ℝ) (hx : 0 ≤ x) : ‖D x‖ ≤ B := by
    calc
      _ ≤ ‖s • g' (s*x)‖ + ‖T • g' (T*x)‖ := norm_sub_le _ _
      _ ≤ s*M+T*M := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg hs,Real.norm_of_nonneg hT]
        exact add_le_add (mul_le_mul_of_nonneg_left (bd _ (mul_nonneg hs hx)) hs)
          (mul_le_mul_of_nonneg_left (bd _ (mul_nonneg hT hx)) hT)
      _ ≤ B := by dsimp only [B]; nlinarith [mul_nonneg (mul_nonneg hs hs) hM,
        mul_nonneg (mul_nonneg hT hT) hM]
  have bE (x : ℝ) (hx : 0 ≤ x) : ‖E x‖ ≤ B := by
    calc
      _ ≤ ‖(s*s) • g'' (s*x)‖ + ‖(T*T) • g'' (T*x)‖ := norm_sub_le _ _
      _ ≤ s*s*M+T*T*M := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg (mul_nonneg hs hs),
          Real.norm_of_nonneg (mul_nonneg hT hT)]
        exact add_le_add (mul_le_mul_of_nonneg_left (be _ (mul_nonneg hs hx)) (mul_nonneg hs hs))
          (mul_le_mul_of_nonneg_left (be _ (mul_nonneg hT hx)) (mul_nonneg hT hT))
      _ ≤ B := by dsimp only [B]; nlinarith [mul_nonneg hs hM,mul_nonneg hT hM]
  have hF0 : F 0 = 0 := by simp [F]
  have hD0 : D 0 = 0 := by simp [D,show g' 0 = 0 from h₀.2.1]
  exact RareAffineHeavyComponent.centered_tail_innovation μ Z hZ hZ0 (by linarith)
    hK hs hT ht hB g g' D h₀.1 mg' mD
    (fun _ hy => primitive h₀.1 gDeriv (fun x hx => (g'Deriv x hx).continuousAt.continuousWithinAt) hy)
    (fun _ hy => primitive hF0 fDeriv (fun x hx => (dDeriv x hx).continuousAt.continuousWithinAt) hy)
    (RareHeavyDerivativeEnvelope.weighted mg' h₀.2.1 hM hk1 hk2 g'Deriv bd be)
    (RareHeavyDerivativeEnvelope.weighted mD hD0 hB0 hk1 hk2 dDeriv bD bE)

end RareHeavyFixedBlock
end
