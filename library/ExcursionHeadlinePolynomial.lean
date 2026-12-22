module

public import ExcursionHeadlineConstants
public import ExcursionAnalyticB

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace ExcursionHeadlineConstants
open ExcursionTaylorBridge ExcursionPhysicalCorrector

theorem physical_B_sign_relation {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) (A : Ω → ℝ) (n r : ℕ)
    (hA : ∀ i : Fin n, Integrable (fun x => A x^(i.val+1)) ρ) :
    jet (B ρ A n) r = (-1:ℝ)^(r+1)*jet (signedB n (moments ρ A)) r := by
  have he : B ρ A n = fun t => -signedB n (moments ρ A) (-t) :=
    funext (ExcursionAnalyticB.physical_B_formula ρ A n hA)
  simp only [he, jet, iteratedDeriv_fun_neg, iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, pow_succ]
  ring

theorem positive_subroot {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) (A : Ω → ℝ) (ha : ∀ x, 0 ≤ A x)
    {κ p : ℝ} (hk : 0 < κ)
    (hpi : Integrable (fun x => (A x)^p) ρ) (hr : (∫ x, (A x)^κ ∂ρ) = 1) :
    0 < ∫ x, (A x)^p ∂ρ := by
  have hpos : 0 ≤ᵐ[ρ] fun x => (A x)^p :=
    .of_forall fun x => Real.rpow_nonneg (ha x) p
  by_contra! h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hpos hpi).1
    (le_antisymm h (integral_nonneg_of_ae hpos))
  have hkz : (fun x => (A x)^κ) =ᵐ[ρ] 0 := by
    filter_upwards [hz] with x hx
    change (A x)^p = 0 at hx
    have haZ : A x = 0 := by
      by_contra hne
      exact (ne_of_gt (Real.rpow_pos_of_pos (lt_of_le_of_ne (ha x) (Ne.symm hne)) _)) hx
    simp [haZ,Real.zero_rpow hk.ne']
  have he := integral_congr_ae hkz
  rw [hr] at he
  norm_num at he

theorem actual_regular_positive {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (A : Ω → ℝ) (hA : Measurable A) (ha : ∀ x, 0 ≤ A x)
    (hnot : ¬ (A =ᵐ[ρ] fun _ => (1:ℝ))) {κ : ℝ} (hk : 0 < κ)
    (hkI : Integrable (fun x => (A x)^κ) ρ) (hroot : (∫ x, (A x)^κ ∂ρ) = 1)
    (n : ℕ) (hn : (n:ℝ) < κ) :
    ∀ r < n, ∃ l : ℝ, 0 < l ∧ jet (B ρ A n) (r+1) = (-1:ℝ)^(r+2)*l := by
  intro r hr
  have hi (i : Fin n) := ExcursionStrictMoment.subroot A hA ha hnot
    (p := ((i.val+1:ℕ):ℝ)) (by positivity) (lt_of_le_of_lt (by exact_mod_cast i.isLt) hn)
    hkI hroot
  have hI (i : Fin n) : Integrable (fun x => (A x)^(i.val+1)) ρ := by
    simpa only [Real.rpow_natCast] using (hi i).1
  have hm (i : Fin n) : 0 < moments ρ A i.val ∧ moments ρ A i.val < 1 := by
    have h₀ := positive_subroot ρ A ha (p := ((i.val+1:ℕ):ℝ)) hk (hi i).1 hroot
    simpa only [moments,Real.rpow_natCast] using And.intro h₀ (hi i).2
  exact ⟨_, signedB_jet_pos n _ hm r hr,physical_B_sign_relation ρ A n (r+1) hI⟩

theorem actual_regular_depends_on_prefix {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ρ : Measure Ω) (ν : Measure Ξ) (A : Ω → ℝ) (D : Ξ → ℝ) (n r : ℕ)
    (hiA : ∀ i : Fin n, Integrable (fun x => (A x)^(i.val+1)) ρ)
    (hiD : ∀ i : Fin n, Integrable (fun x => (D x)^(i.val+1)) ν)
    (hmA : ∀ i : Fin n, moments ρ A i.val ≠ 1)
    (hmD : ∀ i : Fin n, moments ν D i.val ≠ 1)
    (h : ∀ j < r, moments ρ A j = moments ν D j) :
    jet (B ρ A n) r = jet (B ν D n) r := by
  rw [physical_B_sign_relation ρ A n r hiA,physical_B_sign_relation ν D n r hiD,
    signedB_jet_prefix n _ _ hmA hmD r h]

end ExcursionHeadlineConstants
