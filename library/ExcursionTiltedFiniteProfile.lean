module

public import ExcursionIndependentTilt
public import ExcursionTiltedProfileAlgebra
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace ExcursionTiltedFiniteProfile
open RareExcursionComposition ExcursionPrefixReversal

noncomputable def tilt {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) (a : Ω → ℝ) (κ : ℝ) : Measure Ω :=
  ρ.withDensity (fun w => ENNReal.ofReal ((a w)^κ))

theorem tilt_prob {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (a : Ω → ℝ) (ha : ∀ w, 0 ≤ a w)
    {κ : ℝ} (hI : Integrable (fun w => (a w)^κ) ρ)
    (hroot : (∫ w, (a w)^κ ∂ρ) = 1) : IsProbabilityMeasure (tilt ρ a κ) := by
  constructor
  rw [tilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun w => Real.rpow_nonneg (ha w) _),
    hroot, ENNReal.ofReal_one]

theorem measurable_inversePrefixSum {n : ℕ} :
    Measurable (inversePrefixSum : (Fin n → ℝ) → ℝ) := by
  unfold inversePrefixSum
  fun_prop

theorem weighted_reverse_integral {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (A : ℕ → Ω → ℝ) (mA : ∀ j, Measurable (A j)) (hA : ∀ j w, 0 ≤ A j w)
    (hi : iIndepFun A ρ) (hd : ∀ j, Measure.map (A j) ρ = Measure.map (A 0) ρ)
    (n : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (hI : Integrable (fun w => (A 0 w)^κ) ρ)
    (hroot : (∫ w, (A 0 w)^κ ∂ρ) = 1)
    (h : (Fin n → ℝ) → ℝ) (mh : Measurable h) :
    (∫ w, (total (fun j : Fin n => A j w))^κ*h (fun j : Fin n => A j.rev w) ∂ρ) =
      ∫ w : Fin n → Ω, h (fun j => A 0 (w j))
        ∂Measure.pi (fun _ => tilt ρ (A 0) κ) := by
  classical
  let F (v : Fin n → ℝ) := (total v)^κ * h (fun j => v j.rev)
  have mF : Measurable F := by
    apply Measurable.mul
    · exact (Real.continuous_rpow_const hκ.le).measurable.comp (by unfold total; fun_prop)
    · exact mh.comp (Measurable.of_eval (fun _ => measurable_pi_apply _))
  let v (w : Ω) (j : Fin n) := A j w
  let V (w : Fin n → Ω) (j : Fin n) := A 0 (w j)
  have mv : Measurable v := Measurable.of_eval (fun i => mA i)
  have mV : Measurable V := Measurable.of_eval (fun i => (mA 0).comp (measurable_pi_apply i))
  have hmap : ρ.map v = (Measure.pi (fun _ : Fin n => ρ)).map V := by
    unfold v V
    rw [iIndepFun.map_fun_eq_pi_map (fun i : Fin n => (mA i).aemeasurable) (hi.precomp Fin.val_injective),
      Measure.pi_map_pi (fun _ => (mA 0).aemeasurable)]
    simp only [hd]
  let ν := tilt ρ (A 0) κ
  have : IsProbabilityMeasure ν := tilt_prob ρ (A 0) (hA 0) hI hroot
  let g : Ω → ℝ≥0∞ := fun w => ENNReal.ofReal ((A 0 w)^κ)
  have mg : Measurable g := ENNReal.measurable_ofReal.comp
    ((Real.continuous_rpow_const hκ.le).measurable.comp (mA 0))
  let G : (Fin n → Ω) → ℝ≥0∞ := fun w => ∏ i, g (w i)
  have mG : Measurable G := by unfold G; fun_prop
  have hG (w : Fin n → Ω) : G w = ENNReal.ofReal ((total (V w))^κ) := by
    unfold G total
    have hprod (s : Finset (Fin n)) :
        (∏ i ∈ s, A 0 (w i))^κ = ∏ i ∈ s, (A 0 (w i))^κ := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons i s hi ih =>
        rw [Finset.prod_cons, Real.mul_rpow (hA 0 (w i))
          (Finset.prod_nonneg fun j _ => hA 0 (w j)), ih, Finset.prod_cons]
    rw [hprod]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hA 0 (w i)) _)]
  have hR : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Ω) (Fin.revPerm : Equiv.Perm (Fin n)))
      ((Measure.pi (fun _ : Fin n => ν))) (Measure.pi (fun _ : Fin n => ν)) :=
    measurePreserving_piCongrLeft (fun _ => ν) _
  calc
    _ = ∫ w, F (V w) ∂Measure.pi (fun _ : Fin n => ρ) := by
      rw [← integral_map mv.aemeasurable mF.aestronglyMeasurable, hmap,
        integral_map mV.aemeasurable mF.aestronglyMeasurable]
    _ = ∫ w, h (fun j => V w j.rev) ∂Measure.pi (fun _ : Fin n => ν) := by
      rw [← ExcursionIndependentTilt.pi_density ρ ν g mg rfl]
      rw [integral_withDensity_eq_integral_toReal_smul mG (ae_of_all _ fun w =>
        (hG w).symm ▸ ENNReal.ofReal_lt_top) _]
      apply integral_congr_ae
      exact ae_of_all _ fun w => by
        change F (V w) = (G w).toReal • _
        rw [hG, ENNReal.toReal_ofReal (Real.rpow_nonneg (x := total (V w))
          (Finset.prod_nonneg fun i _ => hA 0 (w i)) _)]
        rfl
    _ = _ := by
      change (∫ w, h (fun j => V w j.rev) ∂Measure.pi (fun _ : Fin n => ν)) =
        ∫ w, (h ∘ V) w ∂Measure.pi (fun _ : Fin n => ν)
      rw [← hR.integral_comp' (h ∘ V)]
      apply integral_congr_ae
      exact ae_of_all _ fun w => by
        change h (fun j => V w j.rev) = h (V ((MeasurableEquiv.piCongrLeft
          (fun _ : Fin n => Ω) (Fin.revPerm : Equiv.Perm (Fin n))) w))
        congr 1
        funext j
        unfold V
        have hth := MeasurableEquiv.piCongrLeft_apply_apply Fin.revPerm (β := fun _ => Ω) w j.rev
        simpa only [Fin.revPerm_apply, Fin.rev_rev] using congrArg (A 0) hth.symm


theorem finite_profile {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (A : ℕ → Ω → ℝ) (mA : ∀ j, Measurable (A j)) (hA : ∀ j w, 0 ≤ A j w)
    (hi : iIndepFun A ρ) (hd : ∀ j, Measure.map (A j) ρ = Measure.map (A 0) ρ)
    (n : ℕ) {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x)
    (hI : Integrable (fun w => (A 0 w)^κ) ρ)
    (hroot : (∫ w, (A 0 w)^κ ∂ρ) = 1) (C : ℝ) :
    (∫ w, C*x^(-κ)*(max (prod (fun j => A j w) n - x*sum (fun j => A j w) n) 0)^κ ∂ρ) =
      C * ∫ w : Fin n → Ω, (max (x⁻¹ - inversePrefixSum (fun j => A 0 (w j))) 0)^κ
        ∂Measure.pi (fun _ => tilt ρ (A 0) κ) := by
  let h (v : Fin n → ℝ) := (max (x⁻¹ - inversePrefixSum v) 0)^κ
  have mh : Measurable h := (Real.continuous_rpow_const hκ.le).measurable.comp
    ((measurable_const.sub measurable_inversePrefixSum).max measurable_const)
  calc
    _ = C * ∫ w, (total (fun j : Fin n => A j w))^κ*h (fun j : Fin n => A j.rev w) ∂ρ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun w => by
        dsimp only
        rw [mul_assoc, ExcursionTiltedProfileAlgebra.normalized_weight _ (fun i => hA i w) n hx hκ,
          ExcursionTiltedProfileAlgebra.prod_fin]
    _ = _ := congrArg (C * ·) (weighted_reverse_integral ρ A mA hA hi hd n hκ hI hroot h mh)

end ExcursionTiltedFiniteProfile
