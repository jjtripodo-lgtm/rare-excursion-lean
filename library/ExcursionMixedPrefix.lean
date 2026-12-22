module

public import ExcursionMixedMomentSum
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ExcursionMixedPrefix

local notation "Q" => fun (A : ℕ → _ → ℝ) n x => ∏ i ∈ Finset.range n, A i x
local notation "S" => fun (A : ℕ → _ → ℝ) n x => ∑ i ∈ Finset.range n, Q A i x

private theorem prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i)^p = ∏ i ∈ s, (f i)^p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    rw [Real.mul_rpow (h i) (Finset.prod_nonneg (fun z _ => h z)),ih]

theorem mixed_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ) {j r : ℝ} (hj : 0 < j) (hr : 0 < r) (ρ : ℝ≥0∞)
    (hkMom : ∀ n, (∫⁻ x, ENNReal.ofReal ((A n x)^(j+r)) ∂μ) = 1)
    (hjMom : ∀ n, (∫⁻ x, ENNReal.ofReal ((A n x)^j) ∂μ) = ρ)
    {i n : ℕ} (hin : i ≤ n) :
    (∫⁻ x, ENNReal.ofReal ((Q A n x)^j * (Q A i x)^r) ∂μ) = ρ^(n-i) := by
  let f : ℕ → ℝ → ℝ≥0∞ := fun a y => ENNReal.ofReal (y^(if a < i then j+r else j))
  have hf (a : ℕ) : Measurable (f a) := by
    dsimp [f]
    split_ifs
    · exact (Real.continuous_rpow_const (by positivity)).measurable.ennreal_ofReal
    · exact (Real.continuous_rpow_const hj.le).measurable.ennreal_ofReal
  let Z := fun a => f a ∘ A a
  have hZ (a : ℕ) : Measurable (Z a) := (hf a).comp (hm a)
  have hZi : iIndepFun Z μ := hi.comp f hf
  have hp (x : Ω) : ENNReal.ofReal ((Q A n x)^j * (Q A i x)^r) = ∏ a ∈ Finset.range n, Z a x := by
    let P := Q A i x
    let T : ℝ := ∏ a ∈ Finset.Ico i n, A a x
    have hP : 0 ≤ P := Finset.prod_nonneg (fun a _ => ha a x)
    have hT : 0 ≤ T := Finset.prod_nonneg (fun a _ => ha a x)
    have hsplit : Q A n x = P*T := (Finset.prod_range_mul_prod_Ico (fun a => A a x) hin).symm
    rw [hsplit, Real.mul_rpow hP hT,
      show P^j*T^j*P^r = (P^j*P^r)*T^j by ring,
      ← Real.rpow_add_of_nonneg hP hj.le hr.le, ENNReal.ofReal_mul (Real.rpow_nonneg hP _),
      ← Finset.prod_range_mul_prod_Ico _ hin]
    congr 1
    · change ENNReal.ofReal ((∏ a ∈ Finset.range i, A a x)^(j+r)) = _
      rw [prod_rpow _ _ (fun a => ha a x), ENNReal.ofReal_prod_of_nonneg (fun a _ => Real.rpow_nonneg (ha a x) _)]
      exact Finset.prod_congr rfl (fun a h => by simp [Z,f,Finset.mem_range.mp h])
    · change ENNReal.ofReal ((∏ a ∈ Finset.Ico i n, A a x)^j) = _
      rw [prod_rpow _ _ (fun a => ha a x), ENNReal.ofReal_prod_of_nonneg (fun a _ => Real.rpow_nonneg (ha a x) _)]
      exact Finset.prod_congr rfl (fun a h => by simp [Z,f,not_lt.mpr (Finset.mem_Ico.mp h).1])
  simp_rw [hp]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hZi hZ,
    ← Finset.prod_range_mul_prod_Ico _ hin]
  have hleft : (∏ a ∈ Finset.range i, ∫⁻ x, Z a x ∂μ) = 1 := by
    apply Finset.prod_eq_one
    intro a haa
    simpa [Z,f,Finset.mem_range.mp haa] using hkMom a
  have hright : (∏ a ∈ Finset.Ico i n, ∫⁻ x, Z a x ∂μ) = ρ^(n-i) := by
    trans ∏ _a ∈ Finset.Ico i n, ρ
    · exact Finset.prod_congr rfl (fun a haa => by
        simpa [Z,f,not_lt.mpr (Finset.mem_Ico.mp haa).1] using hjMom a)
    simp
  rw [hleft,hright,one_mul]

theorem bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ) {j r : ℝ} (hj : 0 < j) (hr : 0 < r) {ρ : ℝ≥0∞} (hρ : ρ < 1)
    (hkMom : ∀ n, (∫⁻ x, ENNReal.ofReal ((A n x)^(j+r)) ∂μ) = 1)
    (hjMom : ∀ n, (∫⁻ x, ENNReal.ofReal ((A n x)^j) ∂μ) = ρ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n,
      (∫⁻ x, ENNReal.ofReal ((Q A n x)^j * (S A n x)^r) ∂μ) ≤ C := by
  let F : ℕ → ℕ → Ω → ℝ := fun n i x => (Q A n x)^(j/r) * Q A (n-1-i) x
  have hQm (n : ℕ) : Measurable (Q A n) := Finset.measurable_prod _ (fun a _ => hm a)
  have hQn (n : ℕ) (x : Ω) : 0 ≤ Q A n x := Finset.prod_nonneg (fun a _ => ha a x)
  have hF (n i : ℕ) : Measurable (F n i) :=
    ((hQm n).pow_const _).mul (hQm _)
  have hFn (n i : ℕ) (x : Ω) : 0 ≤ F n i x :=
    mul_nonneg (Real.rpow_nonneg (hQn n x) _) (hQn _ x)
  have he (n : ℕ) (u : ℝ) (x : Ω) (hu : 0 ≤ u) :
      ((Q A n x)^(j/r) * u)^r = (Q A n x)^j * u^r := by
    rw [Real.mul_rpow (Real.rpow_nonneg (hQn n x) _) hu,
      ← Real.rpow_mul (hQn n x), div_mul_cancel₀ _ hr.ne']
  have hFm (n i : ℕ) (hi' : i < n) :
      (∫⁻ x, ENNReal.ofReal ((F n i x)^r) ∂μ) ≤ ρ^i := by
    have hi'' : n-1-i ≤ n := by omega
    have hid : n-(n-1-i) = i+1 := by omega
    simp_rw [F,he n _ _ (hQn (n-1-i) _),
      mixed_moment μ A hm ha hi hj hr ρ hkMom hjMom hi'', hid,pow_succ]
    have hρ' : ρ ≤ 1 := hρ.le
    simpa only [mul_one] using mul_le_mul_right hρ' (ρ^i)
  obtain ⟨C,hC,hbound⟩ := ExcursionMixedMomentSum.geom_bound μ hr hρ F hF hFn hFm
  refine ⟨C,hC,fun n => ?_⟩
  convert hbound n using 1
  apply lintegral_congr
  intro x
  have hsum : ∑ i ∈ Finset.range n, Q A (n-1-i) x = S A n x :=
    Finset.sum_range_reflect (fun i => Q A i x) n
  rw [show (∑ i ∈ Finset.range n, F n i x) = (Q A n x)^(j/r) * S A n x by
    dsimp only [F]
    calc
      _ = (Q A n x)^(j/r) * (∑ i ∈ Finset.range n, Q A (n-1-i) x) := (Finset.mul_sum ..).symm
      _ = _ := congrArg ((Q A n x)^(j/r) * ·) hsum,
    he n _ _ (Finset.sum_nonneg (fun i _ => hQn i x))]

end ExcursionMixedPrefix
end
