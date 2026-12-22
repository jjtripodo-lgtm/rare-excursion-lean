module

public import RareStripHellinger
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Set
namespace RareHellingerProduct
open RareStripHellinger
noncomputable section

def cost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u v : Ω → ℝ) : ℝ :=
  ∫ x, sqH (u x) (v x) ∂μ

def affinity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u v : Ω → ℝ) : ℝ :=
  ∫ x, Real.sqrt (u x)*Real.sqrt (v x) ∂μ

theorem affinity_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u v : Ω → ℝ) (hu : Integrable u μ) (hv : Integrable v μ)
    (hn : ∀ x, 0 ≤ u x) (hm : ∀ x, 0 ≤ v x) :
    Integrable (fun x => Real.sqrt (u x)*Real.sqrt (v x)) μ := by
  have huS := Real.continuous_sqrt.comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hvS := Real.continuous_sqrt.comp_aestronglyMeasurable hv.aestronglyMeasurable
  refine ((hu.add hv).div_const 2).mono' (huS.mul hvS) ?_
  apply ae_of_all
  intro x
  rw [Real.norm_of_nonneg (by positivity)]
  change Real.sqrt (u x)*Real.sqrt (v x) ≤ (u x+v x)/2
  have h₁ := Real.sq_sqrt (hn x)
  have h₂ := Real.sq_sqrt (hm x)
  nlinarith only [sq_nonneg (Real.sqrt (u x)-Real.sqrt (v x)),h₁,h₂]

theorem cost_affinity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u v : Ω → ℝ) (hu : Integrable u μ) (hv : Integrable v μ)
    (hn : ∀ x, 0 ≤ u x) (hm : ∀ x, 0 ≤ v x) :
    Integrable (fun x => sqH (u x) (v x)) μ ∧
      cost μ u v = (∫ x, u x ∂μ)+(∫ x, v x ∂μ)-2*affinity μ u v := by
  have hi := affinity_integrable μ u v hu hv hn hm
  have hEq (x : Ω) : sqH (u x) (v x) = u x+v x-2*(Real.sqrt (u x)*Real.sqrt (v x)) := by
    unfold sqH
    nlinarith only [Real.sq_sqrt (hn x),Real.sq_sqrt (hm x)]
  refine ⟨((hu.add hv).sub (hi.const_mul 2)).congr (ae_of_all _ fun x => (hEq x).symm),?_⟩
  unfold cost affinity
  simp_rw [hEq]
  calc
    _ = (∫ x, (u+v) x ∂μ) - (∫ x, 2*(Real.sqrt (u x)*Real.sqrt (v x)) ∂μ) :=
      integral_sub (hu.add hv) (hi.const_mul _)
    _ = _ := by simp only [Pi.add_apply,integral_add hu hv,integral_const_mul]

theorem cost_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u v : Ω → ℝ) :
    0 ≤ cost μ u v := integral_nonneg (fun _ => sq_nonneg _)

theorem affinity_prod {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : Measure Ω) [SFinite μ] (ν : Measure Γ) [SFinite ν]
    (u v : Ω → ℝ) (a b : Γ → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    affinity (μ.prod ν) (fun z => u z.1*a z.2) (fun z => v z.1*b z.2) =
      affinity μ u v*affinity ν a b := by
  unfold affinity
  rw [← integral_prod_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by dsimp only; rw [Real.sqrt_mul (hu _),Real.sqrt_mul (hv _)]; ring)

theorem cost_prod_le {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : Measure Ω) [SFinite μ] (ν : Measure Γ) [SFinite ν]
    (u v : Ω → ℝ) (a b : Γ → ℝ)
    (iu : Integrable u μ) (iv : Integrable v μ) (ia : Integrable a ν) (ib : Integrable b ν)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hU : (∫ x, u x ∂μ) = 1) (hV : (∫ x, v x ∂μ) = 1)
    (hA : (∫ x, a x ∂ν) = 1) (hB : (∫ x, b x ∂ν) = 1) :
    cost (μ.prod ν) (fun z => u z.1*a z.2) (fun z => v z.1*b z.2) ≤
      cost μ u v+cost ν a b := by
  have h1 := (cost_affinity μ u v iu iv hu hv).2
  have h2 := (cost_affinity ν a b ia ib ha hb).2
  have h3 := (cost_affinity (μ.prod ν) (fun z => u z.1*a z.2) (fun z => v z.1*b z.2)
    (iu.mul_prod ia) (iv.mul_prod ib)
    (fun z => mul_nonneg (hu _) (ha _)) (fun z => mul_nonneg (hv _) (hb _))).2
  rw [integral_prod_mul,integral_prod_mul,affinity_prod μ ν u v a b hu hv,hU,hV,hA,hB] at h3
  rw [hU,hV] at h1
  rw [hA,hB] at h2
  have h1' := cost_nonneg μ u v
  have h2' := cost_nonneg ν a b
  have x : 0 ≤ 1-affinity μ u v := by linarith
  have y : 0 ≤ 1-affinity ν a b := by linarith
  nlinarith only [mul_nonneg x y,h1,h2,h3]

/-- Exact finite convexity bound for a strip's candidate-start mixture. -/
theorem mixture_vs_one {ι : Type*} (S : Finset ι) (w z : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hz : ∀ j, 0 ≤ z j) (hW : ∑ j ∈ S, w j = 1) :
    sqH (∑ j ∈ S, w j*z j) 1 ≤ ∑ j ∈ S, w j*sqH (z j) 1 := by
  have hZ : 0 ≤ ∑ j ∈ S, w j*z j := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hz j)
  have hCS := Real.sum_sqrt_mul_sqrt_le S hw (fun j => mul_nonneg (hw j) (hz j))
  have he (j : ι) : Real.sqrt (w j)*Real.sqrt (w j*z j) = w j*Real.sqrt (z j) := by
    rw [Real.sqrt_mul (hw j),← mul_assoc,Real.mul_self_sqrt (hw j)]
  simp_rw [he,hW,Real.sqrt_one,one_mul] at hCS
  unfold sqH
  simp only [Real.sqrt_one]
  have heq (j : ι) : w j*(Real.sqrt (z j)-1)^2 = w j*z j + w j - 2*(w j*Real.sqrt (z j)) := by
    nlinarith only [congrArg (fun x : ℝ => w j*x) (Real.sq_sqrt (hz j))]
  simp_rw [heq]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hW]
  nlinarith only [Real.sq_sqrt hZ,hCS]

end
end RareHellingerProduct
