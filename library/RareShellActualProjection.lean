module

public import RareCutoffGridLaw
public import RareDyadicShellSequence
public import RareDyadicShellMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace RareCutoffCompound
noncomputable section

def shellTapeLaw (κ R : ℝ) (n : ℕ) : Measure (CountMarks ℝ) :=
  let ν := shellSeq κ R n
  tapeLaw (ν.real univ) (normalization ν)

theorem shellTapeLaw_prob {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (n : ℕ) :
    IsProbabilityMeasure (shellTapeLaw κ R n) := by
  have := shellSeq_finite hκ hR.le n
  have := normalization_probability _ (shellSeq_nonzero hκ hR n)
  exact tapeLaw_probability _ ENNReal.toReal_nonneg _

def shellTapeProduct (κ R : ℝ) : Measure (ℕ → CountMarks ℝ) :=
  Measure.infinitePi (shellTapeLaw κ R)

def jumpCutLaw (ν : Measure ℝ) (F : ℝ → ℝ) (c : ℝ) : Measure ℝ :=
  law (ν.real univ) (-(∫ x, c*x ∂ν)) (normalization ν) F

def jumpObserve (ν : Measure ℝ) (F : ℝ → ℝ) (c : ℝ) : CountMarks ℝ → ℝ :=
  tapeObserve (-(∫ x, c*x ∂ν)) F

def jumpKernel (F : ℝ → ℝ) (c s x : ℝ) : ℂ :=
  Complex.exp ((s*F x:ℝ)*Complex.I)-1-((s*c*x:ℝ)*Complex.I)

theorem jumpKernel_integrable (ν : Measure ℝ) [IsFiniteMeasure ν]
    (F : ℝ → ℝ) (mF : Measurable F) (c s : ℝ) (hx : Integrable (fun x : ℝ => x) ν) :
    Integrable (jumpKernel F c s) ν := by
  let J := fun x => Complex.exp ((s*F x:ℝ)*Complex.I)
  have hm : Measurable J := by dsimp [J]; fun_prop
  exact ((Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    dsimp [J]; rw [Complex.norm_exp_ofReal_mul_I])).sub (integrable_const _)).sub
      (((hx.const_mul (s*c)).ofReal).mul_const _)

theorem jumpCutLaw_characteristic (ν : Measure ℝ) [IsFiniteMeasure ν] (hn : ν univ ≠ 0)
    (F : ℝ → ℝ) (mF : Measurable F) (c s : ℝ) (hx : Integrable (fun x : ℝ => x) ν) :
    charFun (jumpCutLaw ν F c) s = Complex.exp (∫ x, jumpKernel F c s x ∂ν) := by
  let J := fun x => Complex.exp ((s*F x:ℝ)*Complex.I)
  have mJ : Measurable J := by dsimp [J]; fun_prop
  have hJi : Integrable (fun x => J x-1) ν := (Integrable.of_bound mJ.aestronglyMeasurable 1
    (ae_of_all _ fun x => by dsimp [J]; rw [Complex.norm_exp_ofReal_mul_I])).sub (integrable_const _)
  have hsi : Integrable (fun x : ℝ => ((s*c*x:ℝ):ℂ)*Complex.I) ν :=
    ((hx.const_mul (s*c)).ofReal).mul_const _
  rw [jumpCutLaw,normalized_charFun ν hn F mF]
  congr 1
  change ((s * -(∫ x, c*x ∂ν):ℝ):ℂ)*Complex.I+(∫ x, J x-1 ∂ν) =
    ∫ x, J x-1-((s*c*x:ℝ):ℂ)*Complex.I ∂ν
  have hCast : (∫ x : ℝ, ((s*c*x:ℝ):ℂ) ∂ν) = Complex.ofReal (∫ x : ℝ, (s*c*x:ℝ) ∂ν) :=
    integral_complex_ofReal (μ := ν) (f := fun x => s*c*x)
  rw [integral_sub hJi hsi, integral_mul_const, hCast, integral_const_mul,integral_const_mul]
  simp only [Complex.ofReal_mul,Complex.ofReal_neg]
  ring

theorem charFun_independent_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (s : ℝ) :
    charFun (μ.map (fun w => ∑ i, X i w)) s = ∏ i, charFun (μ.map (X i)) s := by
  let f := fun x : ℝ => Complex.exp ((s*x:ℝ)*Complex.I)
  have mf : Measurable f := by dsimp [f]; fun_prop
  have ms : Measurable (fun w => ∑ i, X i w) := Finset.measurable_sum _ fun i _ => hX i
  have hp : iIndepFun (fun i w => f (X i w)) μ := hi.comp (fun _ => f) (fun _ => mf)
  have each (i : ι) : (∫ w, f (X i w) ∂μ) = charFun (μ.map (X i)) s := by
    rw [charFun_apply_real]
    simp only [← Complex.ofReal_mul]
    exact (integral_map (hX i).aemeasurable mf.aestronglyMeasurable).symm
  rw [charFun_apply_real]
  simp only [← Complex.ofReal_mul]
  change (∫ y, f y ∂μ.map (fun w => ∑ i, X i w)) = _
  rw [integral_map ms.aemeasurable mf.aestronglyMeasurable]
  calc
    _ = ∫ w, ∏ i, f (X i w) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun w => by
        dsimp [f]
        rw [Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
    _ = ∏ i, ∫ w, f (X i w) ∂μ :=
      hp.integral_fun_prod_eq_prod_integral (fun i => (mf.comp (hX i)).aestronglyMeasurable)
    _ = _ := by simp [each]

theorem shell_linear_integrable {κ R : ℝ} (hκ : 1 < κ) (n : ℕ) :
    Integrable (fun x : ℝ => x) (shellSeq κ R n) := by
  cases n with
  | zero => exact cutoff_linear_integrable hκ (delta_pos 0)
  | succ n =>
    exact (cutoff_linear_integrable (R := R) hκ (delta_pos (n+1))).mono_measure
      (Measure.restrict_mono_set _ fun _ hx => (show _ ∈ Ioc _ _ from hx).1)

/-- The observed aggregate from the actual independent marked shells is the
actual compound Poisson observation with the combined lower-cutoff intensity. -/
theorem finite_shell_observation_law {κ R : ℝ} (hκ : 1 < κ) (hR : 0 < R)
    (F : ℝ → ℝ) (mF : Measurable F) (c : ℝ) (n : ℕ) :
    let P := shellTapeProduct κ R
    P.map (fun w => ∑ i ∈ Finset.range (n+1), jumpObserve (shellSeq κ R i) F c (w i)) =
      jumpCutLaw (levyCut κ R (delta n)) F c := by
  dsimp only
  let P := shellTapeProduct κ R
  have hκ0 : 0 < κ := by linarith
  have (i : ℕ) : IsProbabilityMeasure (shellTapeLaw κ R i) := shellTapeLaw_prob hκ0 hR i
  have : IsProbabilityMeasure P := inferInstanceAs
    (IsProbabilityMeasure (Measure.infinitePi (shellTapeLaw κ R)))
  have := levyCut_finite hκ0 hR.le (delta_pos n)
  have hn := levyCut_nonzero hκ0 hR (delta_pos n)
  have := normalization_probability _ hn
  have : IsProbabilityMeasure (jumpCutLaw (levyCut κ R (delta n)) F c) :=
    law_probability _ _ ENNReal.toReal_nonneg _ _ mF
  let X := fun i (w : ℕ → CountMarks ℝ) => jumpObserve (shellSeq κ R i) F c (w i)
  have hObs (i : ℕ) : Measurable (jumpObserve (shellSeq κ R i) F c) :=
    sum_marks_measurable _ F mF
  have hX (i : ℕ) : Measurable (X i) := (hObs i).comp (measurable_pi_apply i)
  have hSum : Measurable (fun w => ∑ i ∈ Finset.range (n+1), X i w) :=
    Finset.measurable_sum _ fun i _ => hX i
  have : IsProbabilityMeasure (P.map (fun w => ∑ i ∈ Finset.range (n+1), X i w)) := ⟨by
    rw [Measure.map_apply hSum MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hi : iIndepFun X P := iIndepFun_infinitePi (X := fun i => jumpObserve (shellSeq κ R i) F c) hObs
  have hiFin : iIndepFun (fun i : Fin (n+1) => X i) P := hi.precomp Fin.val_injective
  have hmap (i : ℕ) : P.map (X i) = jumpCutLaw (shellSeq κ R i) F c := by
    change P.map (jumpObserve (shellSeq κ R i) F c ∘ fun w => w i) = _
    rw [← Measure.map_map (hObs i) (measurable_pi_apply i)]
    change ((Measure.infinitePi (shellTapeLaw κ R)).map (fun w => w i)).map _ = _
    rw [Measure.infinitePi_map_eval]
    rfl
  change P.map (fun w => ∑ i ∈ Finset.range (n+1), X i w) = _
  apply Measure.ext_of_charFun
  funext s
  rw [← show (fun w => ∑ i : Fin (n+1), X i w) = (fun w => ∑ i ∈ Finset.range (n+1), X i w) from
    funext (fun w => Fin.sum_univ_eq_sum_range (fun i => X i w) _)]
  rw [charFun_independent_sum P _ (fun i : Fin (n+1) => hX i) hiFin]
  simp_rw [hmap]
  have hCF (i : ℕ) : charFun (jumpCutLaw (shellSeq κ R i) F c) s =
      Complex.exp (∫ x, jumpKernel F c s x ∂shellSeq κ R i) := by
    have := shellSeq_finite hκ0 hR.le i
    exact jumpCutLaw_characteristic _ (shellSeq_nonzero hκ0 hR i) F mF c s (shell_linear_integrable hκ i)
  simp_rw [hCF]
  rw [← Complex.exp_sum, Fin.sum_univ_eq_sum_range
    (fun i : ℕ => ∫ x, jumpKernel F c s x ∂shellSeq κ R i) (n+1)]
  have hI (i : ℕ) (_ : i ∈ Finset.range (n+1)) : Integrable (jumpKernel F c s) (shellSeq κ R i) := by
    have := shellSeq_finite hκ0 hR.le i
    exact jumpKernel_integrable _ F mF c s (shell_linear_integrable hκ i)
  rw [← integral_finsetSum_measure hI,shellSeq_sum,
    jumpCutLaw_characteristic _ hn F mF c s (cutoff_linear_integrable hκ (delta_pos n))]

end
end RareCutoffCompound
