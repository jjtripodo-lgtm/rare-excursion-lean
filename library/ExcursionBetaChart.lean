module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.Inv
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring

@[expose] public section
open Set MeasureTheory

namespace ExcursionBetaChart
noncomputable def toHalfline (t : ℝ) := t / (1-t)

theorem chart_inj : InjOn toHalfline (Ioo (0 : ℝ) 1) := by
  intro a ha b hb h
  have hap : 0 < 1-a := sub_pos.mpr ha.2
  have hbp : 0 < 1-b := sub_pos.mpr hb.2
  have heq := (div_eq_div_iff hap.ne' hbp.ne').mp h
  nlinarith

theorem chart_image : toHalfline '' Ioo (0 : ℝ) 1 = Ioi 0 := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact div_pos ht.1 (sub_pos.mpr ht.2)
  · intro hw
    have hw' : 0 < w := hw
    have hp : 0 < 1+w := by linarith
    have ht : w/(1+w) < 1 := by
      apply (div_lt_iff₀ hp).2
      linarith
    refine ⟨w/(1+w), ⟨div_pos hw' hp, ht⟩, ?_⟩
    unfold toHalfline
    have hn : 1 - w/(1+w) ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
    field_simp [hp.ne',hn]; ring

theorem chart_deriv {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt toHalfline (1/(1-t)^2) t := by
  have hd := (hasDerivAt_id t).div
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    (sub_ne_zero.mpr (ne_of_gt ht.2))
  change HasDerivAt toHalfline ((1*(1-t)-t*(0-1))/(1-t)^2) t at hd
  convert hd using 1
  ring

theorem halfline_substitution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) :
    (∫ w in Ioi (0 : ℝ), g w) =
      ∫ t in Ioo (0 : ℝ) 1, (1/(1-t)^2 : ℝ) • g (toHalfline t) := by
  rw [← chart_image]
  refine (integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ ht => (chart_deriv ht).hasDerivWithinAt) chart_inj g).trans ?_
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  change |((1/(1-t)^2) : ℝ)| • g (toHalfline t) = (1/(1-t)^2 : ℝ) • g (toHalfline t)
  rw [abs_of_nonneg (div_nonneg zero_le_one (sq_nonneg (1-t)))]

end ExcursionBetaChart
