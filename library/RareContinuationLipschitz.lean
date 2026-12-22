module

public import RareBlockCentered

@[expose] public section

open Set
noncomputable section
namespace RareContinuationLipschitz
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scaled_continuation_lipschitz
    {g d e : ℝ → E} {C x S T : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hd : ∀ w ≥ 0, HasDerivAt g (d w) w)
    (he : ∀ w ≥ 0, HasDerivAt d (e w) w)
    (hb : ∀ w ≥ 0, ‖d w‖ ≤ C) (hb' : ∀ w ≥ 0, ‖e w‖ ≤ C) :
    ‖(g ((1+T)*x)-g (T*x))-(g ((1+S)*x)-g (S*x))‖ ≤
      (2*C*x*min 1 x)*|T-S| := by
  let F (t : ℝ) := g ((1+t)*x)-g (t*x)
  let D (t : ℝ) := x • (d ((1+t)*x)-d (t*x))
  have hdF (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (D t) t := by
    have hp : 0 ≤ (1+t)*x := by positivity
    change HasDerivAt ((g ∘ fun y => (1+y)*x) - (g ∘ fun y => y*x)) (D t) t
    simpa only [D,smul_sub,one_mul] using
      (((hd _ hp).scomp t (((hasDerivAt_id' t).const_add 1).mul_const x)).sub
        ((hd _ (mul_nonneg ht hx)).scomp t ((hasDerivAt_id' t).mul_const x)))
  have hbF (t : ℝ) (ht : 0 ≤ t) : ‖D t‖ ≤ 2*C*x*min 1 x := by
    have hlow := mul_nonneg ht hx
    have hhigh : 0 ≤ (1+t)*x := by positivity
    have hcap : ‖d ((1+t)*x)-d (t*x)‖ ≤ 2*C*min 1 x := by
      by_cases h : x ≤ 1
      · rw [min_eq_right h]
        have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (s := Ici 0) (f := d) (f' := e)
          (fun w hw => (he w hw).hasDerivWithinAt) (fun w hw => hb' w hw)
          (convex_Ici 0) (show t*x ∈ Ici 0 from hlow)
          (show (1+t)*x ∈ Ici 0 from hhigh)
        rw [show (1+t)*x-t*x=x by ring,Real.norm_of_nonneg hx] at hh
        exact hh.trans (by nlinarith [mul_nonneg hC hx])
      · rw [min_eq_left ((lt_of_not_ge h).le),mul_one]
        exact (norm_sub_le _ _).trans (by linarith [hb _ hhigh,hb _ hlow])
    dsimp only [D]; rw [norm_smul, Real.norm_of_nonneg hx]
    calc
      _ ≤ x*(2*C*min 1 x) := mul_le_mul_of_nonneg_left hcap hx
      _ = _ := by ring
  exact (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Ici 0) (f := F) (f' := D)
    (fun t ht => (hdF t ht).hasDerivWithinAt) (fun t ht => hbF t ht)
    (convex_Ici 0) (show S ∈ Ici 0 from hS)
    (show T ∈ Ici 0 from hT))

end RareContinuationLipschitz
end
