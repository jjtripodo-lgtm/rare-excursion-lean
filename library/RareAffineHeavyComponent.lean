module

public import RareVectorMellin

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace RareAffineHeavyComponent

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

theorem centered_tail_innovation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hZ : Measurable Z) (hZ0 : ∀ᵐ w ∂μ, 0 ≤ Z w)
    {k C K u v : ℝ} (hk : 0 < k) (hK : 0 ≤ K) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : Tendsto (fun x : ℝ => x^k * (μ {w | x < Z w}).toReal) atTop (𝓝 C))
    (hB : ∀ x > 0, (μ {w | x < Z w}).toReal ≤ K*x^(-k))
    (g g' f' : ℝ → E) (hg0 : g 0 = 0) (mg' : Measurable g') (mf' : Measurable f')
    (hg : ∀ y > 0, g y = ∫ x in Ioo 0 y, g' x)
    (hf : ∀ y > 0, g (u*y) - g (v*y) = ∫ x in Ioo 0 y, f' x)
    (hig : IntegrableOn (fun x : ℝ => ‖g' x‖ * x^(-k)) (Ioi 0))
    (hif : IntegrableOn (fun x : ℝ => ‖f' x‖ * x^(-k)) (Ioi 0)) :
    Tendsto (fun a : ℝ => a^(-k) • ∫ w, (g (u*(a*Z w)) - g (v*(a*Z w))) ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 ((C*k*(u^k-v^k)) • ∫ x in Ioi (0:ℝ), x^(-1-k) • g x)) := by
  let H := (Ioi (0:ℝ)).indicator (fun x => ‖f' x‖ * x^(-k))
  let F := (Ioi (0:ℝ)).indicator f'
  have mF : Measurable F := mf'.indicator measurableSet_Ioi
  have hH : Integrable H := (integrable_indicator_iff measurableSet_Ioi).2 hif
  have hH0 (x : ℝ) : 0 ≤ H x := by
    by_cases hx : x ∈ Ioi (0:ℝ)
    · dsimp only [H]; rw [indicator_of_mem hx]; exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (le_of_lt hx) _)
    · dsimp only [H]; rw [indicator_of_notMem hx]
  have hfPrim (y : ℝ) (hy : 0 ≤ y) :
      g (u*y) - g (v*y) = ∫ x in Iio y, F x := by
    dsimp only [F]; rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,Ioi_inter_Iio]
    rcases hy.eq_or_lt with hy | hy
    · subst y; simp
    · exact hf y hy
  have h := RareVectorTailTest.affine_derivative_limit μ Z hZ hK ht hB
    (fun _ => F) F (fun _ y => g (u*y)-g (v*y))
    (Eventually.of_forall fun _ => mF)
    (Eventually.of_forall fun _ x hx => indicator_of_notMem (fun h => hx.not_gt h) _)
    (fun _ _ => tendsto_const_nhds) H hH hH0
    (Eventually.of_forall fun _ x hx => by dsimp only [F,H]; rw [indicator_of_mem hx,indicator_of_mem hx])
    (by filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a ha
        exact hZ0.mono fun w hw => hfPrim _ (mul_nonneg (le_of_lt ha) hw))
  convert h using 1
  congr 1
  have hbf := RareVectorMellin.primitive_mellin (fun y => g (u*y)-g (v*y)) f' mf' hk hif hf
  have hbg := RareVectorMellin.primitive_mellin g g' mg' hk hig hg
  have hscale (s : ℝ) (hs : 0 ≤ s) : IntegrableOn (fun y : ℝ => y^(-1-k) • g (s*y)) (Ioi 0) := by
    rcases hs.eq_or_lt with hs | hs
    · subst s; simp [hg0]
    have he := (integrableOn_Ioi_comp_mul_left_iff (fun y : ℝ => y^(-1-k) • g y) 0 hs).mpr (by simpa using hbg.1)
    apply (Integrable.smul (s^(1+k)) he).congr
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with y hy
    dsimp
    rw [Real.mul_rpow hs.le (le_of_lt hy),smul_smul,← mul_assoc,←Real.rpow_add hs,
      show 1+k+(-1-k)=0 by ring,Real.rpow_zero,one_mul]
  symm
  calc
    _ = C • (∫ x in Ioi (0:ℝ), x^(-k) • f' x) := by
      rw [← integral_smul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only [F]; rw [indicator_of_mem hx,smul_smul,mul_comm C]
    _ = (C*k) • ∫ x in Ioi (0:ℝ), x^(-1-k) • (g (u*x)-g (v*x)) := by
      rw [hbf.2,smul_smul]
    _ = _ := by
      simp only [smul_sub]
      rw [integral_sub (hscale u hu) (hscale v hv),
        RareVectorMellin.scale g hg0 hu hk,RareVectorMellin.scale g hg0 hv hk,
        ←sub_smul, smul_smul]

end RareAffineHeavyComponent
end
