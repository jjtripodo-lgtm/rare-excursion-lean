module

public import RareCutoffShell

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareCutoffCompound
noncomputable section

def tapeObserve {E : Type*} (b : ℝ) (F : E → ℝ) (w : CountMarks E) : ℝ :=
  b + ∑ i : Fin w.1, F (w.2 i)

theorem projection_observe {E ι : Type*} [Fintype ι] (b u : ι → ℝ)
    (F : ι → E → ℝ) (w : CountMarks E) :
    (∑ i, u i * tapeObserve (b i) (F i) w) =
      tapeObserve (∑ i, u i*b i) (fun x => ∑ i, u i*F i x) w := by
  simp only [tapeObserve,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]

open Complex in
/-- All coordinates reuse the same Poisson count and same jump marks; the
formula is not obtained by falsely tensorizing hypotheses or parameters. -/
theorem shared_grid_characteristic {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    (ν : Measure E) [IsFiniteMeasure ν] (hn : ν univ ≠ 0)
    (b u : ι → ℝ) (F : ι → E → ℝ) (mF : ∀ i, Measurable (F i)) :
    let Q := tapeLaw (ν.real univ) (normalization ν)
    charFun (Q.map (fun w => ∑ i : ι, u i * tapeObserve (b i) (F i) w)) 1 =
      exp (((∑ i : ι, u i*b i):ℝ)*I +
        (∫ x, exp (((∑ i : ι, u i*F i x):ℝ)*I)-1 ∂ν)) := by
  dsimp only
  simp_rw [projection_observe]
  change charFun (law (ν.real univ) (∑ i : ι, u i*b i) (normalization ν)
    (fun x => ∑ i : ι, u i*F i x)) 1 = _
  have hFm : Measurable (fun x => ∑ i : ι, u i*F i x) :=
    Finset.measurable_sum (Finset.univ : Finset ι) (fun i _ => measurable_const.mul (mF i))
  simpa only [one_mul] using
    normalized_charFun ν hn (fun x => ∑ i : ι, u i*F i x) hFm 1 (∑ i, u i*b i)

open Complex in
theorem shared_grid_compensated {ι : Type*} [Fintype ι]
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hn : ν univ ≠ 0)
    (hx : Integrable (fun x : ℝ => x) ν) (h u : ι → ℝ) :
    let Q := tapeLaw (ν.real univ) (normalization ν)
    let B := fun i => -(∫ x : ℝ, h i*x ∂ν)
    let F := fun i (x : ℝ) => Real.log (1+h i*x)
    charFun (Q.map (fun w => ∑ i : ι, u i*tapeObserve (B i) (F i) w)) 1 =
      exp (∫ x, exp (((∑ i : ι, u i*F i x):ℝ)*I)-1-
        (((∑ i : ι, u i*h i)*x:ℝ)*I) ∂ν) := by
  dsimp only
  let B := fun i => -(∫ x : ℝ, h i*x ∂ν)
  let F := fun i (x : ℝ) => Real.log (1+h i*x)
  let J := fun x => exp (((∑ i : ι, u i*F i x):ℝ)*I)
  let θ := ∑ i : ι, u i*h i
  have mF (i : ι) : Measurable (F i) := by dsimp [F]; fun_prop
  have mJ : Measurable J := by
    have hm : Measurable (fun x : ℝ => ∑ i : ι, u i*F i x) :=
      Finset.measurable_sum (Finset.univ : Finset ι) (fun i _ => measurable_const.mul (mF i))
    exact (measurable_ofReal.comp hm).mul_const _ |>.cexp
  have ji : Integrable (fun x => J x-1) ν := (Integrable.of_bound mJ.aestronglyMeasurable 1
    (ae_of_all _ fun x => by dsimp [J]; rw [norm_exp_ofReal_mul_I])).sub (integrable_const _)
  have ix : Integrable (fun x : ℝ => ((θ*x:ℝ):ℂ)*I) ν := ((hx.const_mul θ).ofReal).mul_const _
  have hb : (∑ i, u i*B i) = -θ*(∫ x : ℝ, x ∂ν) := by
    have hB (i : ι) : B i = -(h i*(∫ x : ℝ, x ∂ν)) := by
      unfold B
      rw [integral_const_mul]
    simp_rw [hB]
    unfold θ
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [shared_grid_characteristic ν hn B u F mF]
  congr 1
  change ((∑ i, u i*B i:ℝ):ℂ)*I + (∫ x, J x-1 ∂ν) =
    ∫ x, J x-1-((θ*x:ℝ):ℂ)*I ∂ν
  have hCast : (∫ x : ℝ, ((θ*x:ℝ):ℂ) ∂ν) = Complex.ofReal (∫ x : ℝ, (θ*x:ℝ) ∂ν) :=
    integral_complex_ofReal (μ := ν) (f := fun x => θ*x)
  rw [hb,integral_sub ji ix,integral_mul_const,hCast,integral_const_mul]
  simp only [Complex.ofReal_mul,Complex.ofReal_neg]
  ring

end
end RareCutoffCompound
