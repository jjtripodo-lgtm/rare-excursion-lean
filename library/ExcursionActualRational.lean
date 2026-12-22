module

public import RareExcursionStatements
public import ExcursionHeadlinePolynomial

@[expose] public section

open MeasureTheory Set
namespace ExcursionActualRational
open ExcursionTaylorBridge

theorem RationalPrefix.nat {b : ℕ} (k : ℕ) : RationalPrefix b (fun _ => (k:ℝ)) := by
  simpa only [Rat.cast_natCast] using RationalPrefix.rational (b := b) (k:ℚ)
theorem RationalPrefix.oneDivNat {b : ℕ} (k : ℕ) : RationalPrefix b (fun _ => (1:ℝ)/k) := by
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
    RationalPrefix.rational (b := b) ((1:ℚ)/k)
theorem RationalPrefix.sum {ι : Type*} {b : ℕ} (s : Finset ι)
    (f : ι → (ℕ → ℝ) → ℝ) (h : ∀ i ∈ s, RationalPrefix b (f i)) :
    RationalPrefix b (fun m => ∑ i ∈ s, f i m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RationalPrefix.nat (b := b) 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def masked (b : ℕ) (m : ℕ → ℝ) (i : ℕ) : ℝ := if i < b then m i else 0

theorem masked_coord (b i : ℕ) : RationalPrefix b (fun m => masked b m i) := by
  by_cases h : i < b
  · simpa only [masked,ite_eq_left h] using RationalPrefix.coord h
  · simpa only [masked,ite_eq_right h,Nat.cast_zero] using RationalPrefix.nat (b := b) 0

theorem masked_inv (b i : ℕ) : RationalPrefix b (fun m => (1-masked b m i)⁻¹) := by
  by_cases h : i < b
  · simpa only [masked,ite_eq_left h] using RationalPrefix.invOneMinus h
  · simpa only [masked,ite_eq_right h,sub_zero,inv_one,Nat.cast_one] using RationalPrefix.nat (b := b) 1

theorem explicit_masked_rational (n b : ℕ) (r : ℕ) (i : Fin n) :
    RationalPrefix b (fun m => explicitCoefficient n (masked b m) r i) := by
  induction r using Nat.strong_induction_on generalizing i with
  | ind r hr =>
    induction i using WellFoundedLT.induction with
    | ind i hi =>
      have he : (fun m => explicitCoefficient n (masked b m) r i) = (fun m =>
          ((if r=0 then force n i else 0) +
            (∑ j : Fin i.val, (i.val.choose j.val : ℝ) * (masked b m j.val *
              explicitCoefficient n (masked b m) r (liftBefore i j))) +
            ∑ a : Fin r, ∑ j : Fin n,
              masked b m j.val * ((j.val+1).choose (a.val+1) : ℝ) *
                ((i.val+(a.val+1)).choose j.val : ℝ) *
              explicitCoefficient n (masked b m) (r-(a.val+1)) j) *
              (1-masked b m i.val)⁻¹) := by
        funext m
        rw [explicitCoefficient,div_eq_mul_inv]
      rw [he]
      refine .mul (.add (.add ?_ ?_) ?_) (masked_inv b i.val)
      · by_cases h : r=0
        · simpa only [ite_eq_left h,force] using RationalPrefix.oneDivNat (b := b) (i.val+1)
        · simpa only [ite_eq_right h,Nat.cast_zero] using RationalPrefix.nat (b := b) 0
      · apply RationalPrefix.sum
        intro j _
        exact .mul (RationalPrefix.nat _) (.mul (masked_coord _ _) (hi _ j.isLt))
      · apply RationalPrefix.sum
        intro a _
        apply RationalPrefix.sum
        intro j _
        exact .mul (.mul (.mul (masked_coord _ _) (RationalPrefix.nat _))
          (RationalPrefix.nat _)) (hr _ (by have ha := a.isLt; omega) j)

noncomputable def regularExpr (n r : ℕ) (m : ℕ → ℝ) : ℝ :=
  ∑ j : Fin n, if j.val+1 ≤ r then masked r m j.val *
    explicitCoefficient n (masked r m) (r-(j.val+1)) j else 0

theorem regularExpr_rational (n r : ℕ) : RationalPrefix r (regularExpr n r) := by
  unfold regularExpr
  apply RationalPrefix.sum
  intro j _
  by_cases h : j.val+1 ≤ r
  · simp only [ite_eq_left h]
    exact .mul (masked_coord _ _) (explicit_masked_rational _ _ _ _)
  · simpa only [ite_eq_right h,Nat.cast_zero] using RationalPrefix.nat (b := r) 0

theorem regularExpr_eq (n r : ℕ) (m : ℕ → ℝ) (hm : ∀ i : Fin n, m i.val ≠ 1) :
    jet (signedB n m) r = regularExpr n r m := by
  have hm' (i : Fin n) : masked r m i.val ≠ 1 := by
    by_cases h : i.val < r
    · simpa only [masked,ite_eq_left h] using hm i
    · simp [masked,h]
  rw [signedB_jet_prefix n m (masked r m) hm hm' r (fun j h => by simp only [masked,ite_eq_left h]),
    signedB_jet n (masked r m) hm']
  simp only [regularExpr, jet_matches_explicit n (masked r m) hm']

/-- Exact rational dependence of the sign-normalized Taylor coefficient. -/
theorem actual_regular_rational {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (A : Ω → ℝ)
    (hA : Measurable A) (ha : ∀ x, 0 ≤ A x)
    (hnot : ¬ (A =ᵐ[ρ] fun _ => (1:ℝ))) {κ : ℝ} (hk : 0 < κ)
    (hkI : Integrable (fun x => (A x)^κ) ρ) (hr : (∫ x, (A x)^κ ∂ρ) = 1)
    (n : ℕ) (hn : (n:ℝ) < κ) :
    ∀ r < n,
      let l := regularExpr n (r+1)
      RationalPrefix (r+1) l ∧ 0 < l (moments ρ A) ∧
      jet (ExcursionPhysicalCorrector.B ρ A n) (r+1) = (-1:ℝ)^(r+2)*l (moments ρ A) := by
  intro r hnr
  have hi (j : Fin n) := ExcursionStrictMoment.subroot A hA ha hnot
    (p := ((j.val+1:ℕ):ℝ)) (by positivity) (lt_of_le_of_lt (by exact_mod_cast j.isLt) hn)
    hkI hr
  have hI (j : Fin n) : Integrable (fun x => (A x)^(j.val+1)) ρ := by
    simpa only [Real.rpow_natCast] using (hi j).1
  have hm (j : Fin n) : 0 < moments ρ A j.val ∧ moments ρ A j.val < 1 := by
    have h₀ := ExcursionHeadlineConstants.positive_subroot ρ A ha (p := ((j.val+1:ℕ):ℝ))
      hk (hi j).1 hr
    simpa only [moments,Real.rpow_natCast] using And.intro h₀ (hi j).2
  exact ⟨regularExpr_rational _ _, (regularExpr_eq n (r+1) _ (fun j => (hm j).2.ne)).symm ▸
    signedB_jet_pos n _ hm r hnr, (ExcursionHeadlineConstants.physical_B_sign_relation ρ A n _ hI).trans
      (congrArg (fun x => (-1:ℝ)^(r+2)*x) (regularExpr_eq n (r+1) _ (fun j => (hm j).2.ne)))⟩

end ExcursionActualRational
