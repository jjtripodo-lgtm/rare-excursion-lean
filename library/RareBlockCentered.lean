module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section

open Set
namespace RareBlockCentered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem mvt {f f' : ℝ → E} {a C y z : ℝ}
    (hd : ∀ w ≥ a, HasDerivAt f (f' w) w)
    (hb : ∀ w ≥ a, ‖f' w‖ ≤ C) (hy : a ≤ y) (hz : a ≤ z) :
    ‖f z - f y‖ ≤ C * |z-y| := by
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Ici a) (f := f) (f' := f')
      (fun w hw => (hd w hw).hasDerivWithinAt)
      (fun w hw => hb w hw) (convex_Ici a) hy hz)

private theorem capped {f f' : ℝ → E} {a C y z : ℝ}
    (hC : 0 ≤ C) (hd : ∀ w ≥ a, HasDerivAt f (f' w) w)
    (hf : ∀ w ≥ a, ‖f w‖ ≤ C)
    (hb : ∀ w ≥ a, ‖f' w‖ ≤ C) (hy : a ≤ y) (hz : a ≤ z) :
    ‖f z - f y‖ ≤ 2*C*min 1 |z-y| := by
  by_cases h : |z-y| ≤ 1
  · rw [min_eq_right h]
    have h0 : 0 ≤ |z-y| := abs_nonneg _
    exact (mvt hd hb hy hz).trans (by nlinarith [mul_nonneg hC h0])
  · rw [min_eq_left (le_of_lt (lt_of_not_ge h)), mul_one]
    calc
      ‖f z - f y‖ ≤ ‖f z‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ 2*C := by linarith [hf y hy, hf z hz]


private theorem shift {f : ℝ → E} {c y : ℝ} {v : E}
    (h : HasDerivAt f v (y+c)) :
    HasDerivAt (fun u => f (u+c)) v y := by
  simpa [Function.comp_def] using h.scomp y ((hasDerivAt_id' y).add_const c)

noncomputable def D (g : ℝ → E) (g' : ℝ → E) (b x T : ℝ) : E :=
  g (b+x*(1+T)) - g (b+x*T) - x • g' b

/-- The manuscript's centered block difference bound, valid also for complex g. -/
theorem centered_shift_bound
    {g g₁ g₂ g₃ : ℝ → E} {a C b x T : ℝ}
    (ha : a ≤ 0) (hb : a ≤ b) (hx : 0 ≤ x) (hT : 0 ≤ T)
    (hC : 0 ≤ C)
    (hd₀ : ∀ w ≥ a, HasDerivAt g (g₁ w) w)
    (hd₁ : ∀ w ≥ a, HasDerivAt g₁ (g₂ w) w)
    (hd₂ : ∀ w ≥ a, HasDerivAt g₂ (g₃ w) w)
    (h₁ : ∀ w ≥ a, ‖g₁ w‖ ≤ C)
    (h₂ : ∀ w ≥ a, ‖g₂ w‖ ≤ C)
    (h₃ : ∀ w ≥ a, ‖g₃ w‖ ≤ C) :
    ‖D g g₁ b x T - D g g₁ 0 x T‖
       ≤ 4*C * min 1 |b| * x * min 1 (x*(1+T)) := by
  let M : ℝ := 2*C*min 1 |b|
  let F : ℝ → E := fun w => g₁ (w+b) - g₁ w
  let F' : ℝ → E := fun w => g₂ (w+b) - g₂ w
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  have hapos (w : ℝ) (hw : 0 ≤ w) : a ≤ w+b := by linarith
  have hFb (w : ℝ) (hw : 0 ≤ w) : ‖F w‖ ≤ M := by
    have h := capped hC hd₁ h₁ h₂ (ha.trans hw) (hapos w hw)
    simpa [F, M, show w+b-w=b by ring] using h
  have hF'b (w : ℝ) (hw : 0 ≤ w) : ‖F' w‖ ≤ M := by
    have h := capped hC hd₂ h₂ h₃ (ha.trans hw) (hapos w hw)
    simpa [F', M, show w+b-w=b by ring] using h
  have hFd (w : ℝ) (hw : 0 ≤ w) : HasDerivAt F (F' w) w :=
    (shift (hd₁ _ (hapos w hw))).sub (hd₁ w (ha.trans hw))
  have hFc (w : ℝ) (hw : 0 ≤ w) : ‖F w - F 0‖ ≤ 2*M*min 1 w := by
    simpa [abs_of_nonneg hw] using
      (capped hM hFd hFb hF'b (le_refl (0 : ℝ)) hw)
  let G : ℝ → E := fun w => g (w+b) - g w - w • F 0
  have hGd (w : ℝ) (hw : 0 ≤ w) : HasDerivAt G (F w - F 0) w := by
    simpa [Pi.sub_def, G, F] using
      (((shift (hd₀ _ (hapos w hw))).sub (hd₀ w (ha.trans hw))).sub
          ((hasDerivAt_id' w).smul_const (F 0)))
  have hlow : 0 ≤ x*T := mul_nonneg hx hT
  have horder : x*T ≤ x*(1+T) := by nlinarith
  have hres : ‖G (x*(1+T)) - G (x*T)‖ ≤ (2*M*min 1 (x*(1+T))) * x := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Icc (x*T) (x*(1+T))) (f := G) (f' := fun w => F w - F 0)
      (fun w hw => (hGd w (hlow.trans hw.1)).hasDerivWithinAt)
      (fun w hw => (hFc w (hlow.trans hw.1)).trans
        (mul_le_mul_of_nonneg_left (min_le_min_left 1 hw.2) (by positivity)))
      (convex_Icc _ _) (left_mem_Icc.mpr horder) (right_mem_Icc.mpr horder)
    simpa only [Real.norm_eq_abs, show x*(1+T)-x*T=x by ring, abs_of_nonneg hx] using h
  have hG : G (x*(1+T)) - G (x*T) = D g g₁ b x T - D g g₁ 0 x T := by
    simp only [G, F, D, zero_add, smul_sub]
    -- Express differences with the same x-sized scalar increments.
    rw [show (x*(1+T)) • g₁ b = (x*T+x) • g₁ b by congr 1; ring,
        show (x*(1+T)) • g₁ 0 = (x*T+x) • g₁ 0 by congr 1; ring]
    simp only [add_smul]
    rw [add_comm (x*(1+T)) b, add_comm (x*T) b]
    abel
  rw [hG] at hres
  exact hres.trans_eq (by dsimp [M]; ring)


/-- The manuscript's unshifted centered block bound. In particular the test has
quadratic cost when its incidence x(1+T) is small, and linear cost otherwise. -/
theorem centered_block_bound
    {g g₁ g₂ : ℝ → E} {a C b x T : ℝ}
    (hb : a ≤ b) (hx : 0 ≤ x) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hd₀ : ∀ w ≥ a, HasDerivAt g (g₁ w) w)
    (hd₁ : ∀ w ≥ a, HasDerivAt g₁ (g₂ w) w)
    (h₁ : ∀ w ≥ a, ‖g₁ w‖ ≤ C)
    (h₂ : ∀ w ≥ a, ‖g₂ w‖ ≤ C) :
    ‖D g g₁ b x T‖ ≤ 2*C*x*min 1 (x*(1+T)) := by
  let G : ℝ → E := fun w => g (w+b) - w • g₁ b
  have hlow : 0 ≤ x*T := mul_nonneg hx hT
  have horder : x*T ≤ x*(1+T) := by nlinarith
  have hd (w : ℝ) (hw : 0 ≤ w) : HasDerivAt G (g₁ (w+b)-g₁ b) w := by
    simpa [Pi.sub_def, G] using
      (shift (hd₀ (w+b) (by linarith))).sub ((hasDerivAt_id' w).smul_const (g₁ b))
  have hg (w : ℝ) (hw : 0 ≤ w) : ‖g₁ (w+b)-g₁ b‖ ≤ 2*C*min 1 w := by
    simpa [show w+b-b=w by ring, abs_of_nonneg hw] using
      (capped hC hd₁ h₁ h₂ hb (show a ≤ w+b by linarith))
  have hres : ‖G (x*(1+T)) - G (x*T)‖ ≤ (2*C*min 1 (x*(1+T)))*x := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Icc (x*T) (x*(1+T))) (f := G) (f' := fun w => g₁ (w+b)-g₁ b)
      (fun w hw => (hd w (hlow.trans hw.1)).hasDerivWithinAt)
      (fun w hw => (hg w (hlow.trans hw.1)).trans
        (mul_le_mul_of_nonneg_left (min_le_min_left 1 hw.2) (by positivity)))
      (convex_Icc _ _) (left_mem_Icc.mpr horder) (right_mem_Icc.mpr horder)
    simpa only [Real.norm_eq_abs, show x*(1+T)-x*T=x by ring, abs_of_nonneg hx] using h
  have hG : G (x*(1+T)) - G (x*T) = D g g₁ b x T := by
    simp only [G, D]
    rw [add_comm (x*(1+T)) b, add_comm (x*T) b]
    rw [show x*(1+T) = x*T+x by ring, add_smul]
    abel
  rw [hG] at hres
  exact hres.trans_eq (by ring)

/-- Error when the initial centered observation subtracts epsilon. -/
theorem unit_centering_error
    {g g₁ g₂ : ℝ → E} {a C b s ε : ℝ}
    (hb : a ≤ b) (hε : 0 ≤ ε) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hfloor : a ≤ b+s-ε)
    (hd₀ : ∀ w ≥ a, HasDerivAt g (g₁ w) w)
    (hd₁ : ∀ w ≥ a, HasDerivAt g₁ (g₂ w) w)
    (h₂ : ∀ w ≥ a, ‖g₂ w‖ ≤ C) :
    ‖g (b+s-ε)-g (b+s)+ε • g₁ b‖ ≤ C * ε * (ε+s) := by
  let G : ℝ → E := fun w => g (w+b)-w • g₁ b
  have hd (w : ℝ) (hw : w ∈ Icc (s-ε) s) :
      HasDerivWithinAt G (g₁ (w+b) - g₁ b) (Icc (s-ε) s) w := by
    have hlo : a ≤ w+b := by have := hw.1; linarith
    have h := (shift (hd₀ (w+b) hlo)).sub ((hasDerivAt_id' w).smul_const (g₁ b))
    simpa [Pi.sub_def, G] using h.hasDerivWithinAt (s := Icc (s-ε) s)
  have hbound (w : ℝ) (hw : w ∈ Icc (s-ε) s) : ‖g₁ (w+b)-g₁ b‖ ≤ C*(ε+s) := by
    have hlo : a ≤ w+b := by have := hw.1; linarith
    have h := mvt hd₁ h₂ hb hlo
    rw [show w+b-b=w by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by have := hw.1; linarith,
      by have := hw.2; linarith⟩) hC)
  have hse : s-ε ≤ s := by linarith
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    (convex_Icc _ _) (right_mem_Icc.mpr hse) (left_mem_Icc.mpr hse)
  have hG : G (s-ε)-G s = g (b+s-ε)-g (b+s)+ε • g₁ b := by
    simp only [G, show s-ε+b=b+s-ε by ring, add_comm s b, sub_smul]
    abel
  rw [hG] at H
  simpa only [Real.norm_eq_abs, show s-ε-s = -ε by ring, abs_neg,
    abs_of_nonneg hε, mul_right_comm C (ε+s) ε] using H

end RareBlockCentered
