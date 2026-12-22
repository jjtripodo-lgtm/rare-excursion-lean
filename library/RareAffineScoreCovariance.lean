module

public import RareAffineSecondMoment
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace RareAffineScoreCovariance
open ExcursionPerpetuityAtRoot
noncomputable section

def visit {Ω : Type*} (A : ℕ → Ω → ℝ) (i : ℕ) :=
  perpetuity (fun n => A (i+n))

theorem covariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ) (mA : ∀ i, Measurable (A i))
    (ha : ∀ i x, 0 ≤ A i x) (hi : iIndepFun A μ)
    (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hI : Integrable (A 0) μ) (hI₂ : Integrable (fun x => (A 0 x)^2) μ)
    {q r : ℝ} (hq : (∫ x, A 0 x ∂μ) = q) (hr : (∫ x, (A 0 x)^2 ∂μ) = r)
    (hq1 : q < 1) (hr1 : r < 1) (i d : ℕ) :
    (∀ j, (∫ x, visit A j x ∂μ) = 1/(1-q)) ∧
    (∀ j, MemLp (visit A j) 2 μ) ∧
    ((∫ x, visit A i x * visit A (i+d) x ∂μ) - (1/(1-q))^2 =
      q^d * ((∫ x, (visit A 0 x)^2 ∂μ) - (1/(1-q))^2)) := by
  let B (i : ℕ) : ℕ → Ω → ℝ := fun n => A (i+n)
  have mb (i n : ℕ) : Measurable (B i n) := mA _
  have ib (i : ℕ) : iIndepFun (B i) μ := hi.precomp (by intro a b hab; omega)
  have hdb (i n : ℕ) : Measure.map (B i n) μ = Measure.map (B i 0) μ :=
    (hd _).trans (hd _).symm
  have shift_int (f : ℝ → ℝ) (mf : Measurable f) (i : ℕ) :
      (∫ x, f (B i 0 x) ∂μ) = ∫ x, f (A 0 x) ∂μ := by
    rw [← integral_map (mb i 0).aemeasurable mf.aestronglyMeasurable,
      show Measure.map (B i 0) μ = Measure.map (A 0) μ from hd _,
      integral_map (mA 0).aemeasurable mf.aestronglyMeasurable]
  have shift_integ (f : ℝ → ℝ) (mf : Measurable f) (i : ℕ)
      (hf : Integrable (fun x => f (A 0 x)) μ) : Integrable (fun x => f (B i 0 x)) μ := by
    apply (integrable_map_measure mf.aestronglyMeasurable (mb i 0).aemeasurable).1
    rw [show Measure.map (B i 0) μ = Measure.map (A 0) μ from hd _]
    exact (integrable_map_measure mf.aestronglyMeasurable (mA 0).aemeasurable).2 hf
  have hq' (i : ℕ) : (∫ x, B i 0 x ∂μ) = q :=
    (shift_int id measurable_id i).trans hq
  have hb' (i : ℕ) := shift_integ id measurable_id i hI
  have join (i : ℕ) := RareAffineSecondMoment.affine_joint_of_first_moment μ
    (B i) (mb i) (fun n x => ha (i+n) x) (ib i) (hdb i) (hb' i) (hq' i ▸ hq1)
  have he (i : ℕ) : visit A i =ᵐ[μ] fun x => 1 + A i x * visit A (i+1) x := by
    simpa only [B,visit,Nat.add_zero,Nat.add_right_comm,Nat.add_assoc] using (join i).2.1
  have hmap (i : ℕ) : Measure.map (visit A i) μ = Measure.map (visit A (i+1)) μ := by
    simpa only [B,visit,Nat.add_right_comm,Nat.add_assoc] using (join i).2.2
  have hs (i : ℕ) : Measure.map (visit A i) μ = Measure.map (visit A 0) μ := by
    induction i with
    | zero => rfl
    | succ n ih => exact (hmap n).symm.trans ih
  have mv (i : ℕ) : Measurable (visit A i) :=
    ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval (mb i))
  have hsq (i : ℕ) : Integrable (fun x => (visit A i x)^2) μ := by
    simpa only [visit, Real.rpow_two] using RareAffineSecondMoment.perpetuity_integrable_of_subcritical
      μ (B i) (mb i) (fun n x => ha (i+n) x) (ib i) (hdb i) (p := 2) (by norm_num)
      (by simpa only [Real.rpow_two] using shift_integ (fun x => x^2) (by fun_prop) i hI₂)
      (by rw [show (∫ x, (B i 0 x)^(2:ℝ) ∂μ) = r from by
        simpa only [Real.rpow_two] using (shift_int (fun x => x^2) (by fun_prop) i).trans hr]; exact hr1)
  have lp (i : ℕ) : MemLp (visit A i) 2 μ :=
    (memLp_two_iff_integrable_sq (mv i).aestronglyMeasurable).2 (hsq i)
  have mean (i : ℕ) : (∫ x, visit A i x ∂μ) = 1/(1-q) := by
    have h := RareAffineSecondMoment.iid_affine_first_second μ (B i) (mb i)
      (fun n x => ha (i+n) x) (ib i) (hdb i) (hb' i)
      (shift_integ (fun x => x^2) (by fun_prop) i hI₂) (hq' i)
      ((shift_int (fun x => x^2) (by fun_prop) i).trans hr) hq1 hr1
    dsimp only at h
    have hx : (fun x => 1 + ∑' n, ∏ j ∈ Finset.range (n+1), B i (j+1) x) =ᵐ[μ]
        visit A (i+1) := by
      filter_upwards [(join i).1] with x hx
      have hh : Summable (fun n => ∏ j ∈ Finset.range n, B i (j+1) x) :=
        ((hasSum_iff_tendsto_nat_of_nonneg
          (fun n => Finset.prod_nonneg fun k _ => ha _ _) _).2 hx).summable
      have hsplit := hh.tsum_eq_zero_add
      simpa only [visit,perpetuity,Finset.prod_range_zero,B,Nat.add_right_comm,Nat.add_assoc] using hsplit.symm
    have hm : (∫ x, visit A i x ∂μ) = ∫ x, visit A (i+1) x ∂μ := by
      change (∫ x, id (visit A i x) ∂μ) = ∫ x, id (visit A (i+1) x) ∂μ
      rw [← integral_map (mv i).aemeasurable measurable_id.aestronglyMeasurable,hmap i,
        integral_map (mv _).aemeasurable measurable_id.aestronglyMeasurable]
    rw [hm, integral_congr_ae hx.symm,integral_add (integrable_const _) h.1, h.2.2.1]
    simp
    field_simp; ring
  have mult (i j : ℕ) (hij : i < j) : IndepFun (A i)
      (fun x => visit A (i+1) x * visit A j x) μ := by
    let S : Set ℕ := {i}
    let T : Set ℕ := {k | i < k}
    have hdis : Disjoint S T := by simp [S,T,Set.disjoint_singleton_left]
    have hh := iIndepFun.indepFun_set S T hdis hi mA
    let P : (ℕ → ℝ) → ℝ := perpetuity (fun n a => a n)
    have hp : Measurable P := ExcursionAffine.measurable_perpetuity
    let g (a : T → ℝ) := P (fun n => a ⟨i+1+n, by dsimp [T]; omega⟩) *
      P (fun n => a ⟨j+n, by dsimp [T]; omega⟩)
    have mg : Measurable g := (hp.comp (Measurable.of_eval (fun _ => measurable_pi_apply _))).mul
      (hp.comp (Measurable.of_eval (fun _ => measurable_pi_apply _)))
    exact hh.comp (measurable_pi_apply ⟨i,by simp [S]⟩) mg
  have step (i j : ℕ) (hij : i < j) :
      (∫ x, visit A i x * visit A j x ∂μ) =
      1/(1-q) + q * (∫ x, visit A (i+1) x * visit A j x ∂μ) := by
    let f := fun x => visit A (i+1) x * visit A j x
    have hf : Integrable f μ := (lp _).integrable_mul (lp _)
    have hAi : Integrable (A i) μ := by simpa [B] using hb' i
    have hi' := mult i j hij
    have hprod : Integrable (fun x => A i x * f x) μ :=
      hi'.integrable_mul hAi hf
    have heq : (fun x => visit A i x * visit A j x) =ᵐ[μ]
        fun x => visit A j x + A i x * f x := by
      filter_upwards [he i] with x hx
      dsimp [f]
      rw [hx]
      ring
    rw [integral_congr_ae heq, integral_add ((lp j).integrable (by norm_num)) hprod,
      mean j]
    have hiEq := hi'.integral_mul_eq_mul_integral hAi.aestronglyMeasurable hf.aestronglyMeasurable
    change (∫ x, A i x * f x ∂μ) = _ at hiEq
    rw [hiEq]
    simpa only [B,Nat.add_zero] using congrArg (fun y : ℝ => 1/(1-q) + y * (∫ x, f x ∂μ)) (hq' i)
  refine ⟨mean,lp,?_⟩
  induction d generalizing i with
  | zero =>
      simp only [Nat.add_zero,pow_zero,one_mul]
      simp_rw [← pow_two]
      let f : ℝ → ℝ := fun z => z^2
      have mf : Measurable f := by fun_prop
      change (∫ x, f (visit A i x) ∂μ) - _ = (∫ x, f (visit A 0 x) ∂μ) - _
      rw [← integral_map (mv i).aemeasurable mf.aestronglyMeasurable,
        hs i,integral_map (mv 0).aemeasurable mf.aestronglyMeasurable]
  | succ d ih =>
      rw [step i _ (by omega), show i+(d+1)=i+1+d by omega,pow_succ]
      have hn : 1-q ≠ 0 := by linarith
      have hid : 1/(1-q) - (1/(1-q))^2 + q*(1/(1-q))^2 = 0 := by
        field_simp; ring
      linear_combination q * ih (i+1) + hid

end
end RareAffineScoreCovariance
