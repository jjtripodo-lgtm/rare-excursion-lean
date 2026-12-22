module

public import RareRawStationaryBlock
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal
namespace RareActualCappedVisit
open RareRawStationaryBlock
noncomputable section

/-- Raw likelihood when a geometric visit is capped to d emitted frames.
The terminal value 1 integrates out the unobserved continuation, rather than
forcing a physical exit on the final frame. -/
def cap {Ω : Type*} (A : ℕ → Ω → ℝ) (c : ℝ) : ℕ → ℕ → Ω → ℝ
  | 0, _, _ => 1
  | d+1, i, w => A i w * (c + cap A c d (i+1) w)

def pref {Ω : Type*} (A : ℕ → Ω → ℝ) (d i : ℕ) (w : Ω) : ℝ :=
  ∏ j ∈ Finset.range d, A (i+j) w

theorem cap_nonneg {Ω : Type*} (A : ℕ → Ω → ℝ) (hA : ∀ i w, 0 ≤ A i w)
    {c : ℝ} (hc : 0 ≤ c) (d i : ℕ) (w : Ω) : 0 ≤ cap A c d i w := by
  induction d generalizing i with
  | zero => exact zero_le_one
  | succ d ih => exact mul_nonneg (hA i w) (add_nonneg hc (ih (i+1)))

theorem cap_measurable {Ω : Type*} {m : MeasurableSpace Ω} (A : ℕ → Ω → ℝ) (c : ℝ)
    (D : ℕ) (hA : ∀ j < D, Measurable[m] (A j)) (d i : ℕ) (h : i+d ≤ D) :
    Measurable[m] (cap A c d i) := by
  induction d generalizing i with
  | zero => exact measurable_const
  | succ d ih => exact (hA i (by omega)).mul (measurable_const.add (ih (i+1) (by omega)))

theorem diff_cap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ n, Measurable (A n)) (hi : iIndepFun A μ)
    (hpos : ∀ n x, 0 ≤ A n x) (r : ℝ≥0∞) (hr : r < 1)
    (hm : ∀ n, (∫⁻ x, ENNReal.ofReal (A n x) ∂μ) = r) (c : ℝ) (d i : ℕ) :
    ∀ᵐ x ∂μ, Z c i (fun j => A j x) - cap A c d i x =
      pref A d i x * (Z c (i+d) (fun j => A j x)-1) := by
  induction d generalizing i with
  | zero => exact ae_of_all _ (fun x => by simp [cap,pref])
  | succ d ih =>
    filter_upwards [ih (i+1),backward_recurrence A hA hi hpos r hr hm c i] with x hx hy
    have hp : pref A (d+1) i x = A i x * pref A d (i+1) x := by
      unfold pref
      rw [Finset.prod_range_succ']
      simp only [Nat.add_zero, ← Nat.add_assoc]
      rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [show i+j+1=i+1+j by omega]
    rw [hy,cap,hp,show i+(d+1)=i+1+d by omega,mul_assoc, ← hx]
    ring

theorem actual_cap_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ) (hA : ∀ n, Measurable (A n)) (hi : iIndepFun A μ)
    (hpos : ∀ n x, 0 ≤ A n x) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hM : ∀ n, (∫⁻ x, ENNReal.ofReal (A n x) ∂μ) = ENNReal.ofReal q) (d : ℕ) :
    let W := fun x (j : Fin d) => A j x
    let m := MeasurableSpace.comap W inferInstance
    let c := (1-q)/q
    let Z0 := fun x => Z c 0 (fun j => A j x)
    μ[Z0 | m] =ᵐ[μ] cap A c d 0 := by
  dsimp only
  let W := fun x (j : Fin d) => A j x
  let m : MeasurableSpace Ω := MeasurableSpace.comap W inferInstance
  let : MeasurableSpace Ω := mΩ
  let c := (1-q)/q
  let Z0 := fun x => Z c 0 (fun j => A j x)
  let Zd := fun x => Z c d (fun j => A j x)
  let Q := pref A d 0
  let C := cap A c d 0
  change μ[Z0 | m] =ᵐ[μ] C
  have hmW : Measurable W := Measurable.of_eval (fun j => hA j)
  have hm : m ≤ mΩ := hmW.comap_le
  have hA' (j : ℕ) (hj : j < d) : Measurable[m] (A j) := by
    exact (measurable_pi_apply (⟨j,hj⟩ : Fin d)).comp (comap_measurable W)
  have hCm : Measurable[m] C := cap_measurable A c d hA' d 0 (by omega)
  have hQm : Measurable[m] Q := Finset.measurable_prod _ (fun j hj =>
    by simpa only [Nat.zero_add] using hA' j (Finset.mem_range.mp hj))
  have hrc : ENNReal.ofReal q < 1 := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).2 hq1
  have hdiff : Z0 - C =ᵐ[μ] Q * (Zd - 1) := by
    filter_upwards [diff_cap μ A hA hi hpos (ENNReal.ofReal q) hrc hM c d 0] with x hx
    simpa only [Z0,C,Q,Zd,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,Nat.zero_add] using hx
  have hZ0 := (single_visit_mean_one A hA hi hpos q hq0 hq1 hM 0).1
  obtain ⟨hZd,hZd1⟩ := single_visit_mean_one A hA hi hpos q hq0 hq1 hM d
  have hZdM : Measurable Zd := (measurable_Z c d).comp (Measurable.of_eval hA)
  have hQn (x) : 0 ≤ Q x := Finset.prod_nonneg (fun j _ => hpos (0+j) x)
  have hQi : Integrable Q μ := by
    refine ⟨(hQm.mono hm le_rfl).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all μ hQn)).2 ?_⟩
    have hprod := ExcursionPrefixAE.iid_prefix_moment μ A 1 (by norm_num) hA hpos hi
      (ENNReal.ofReal q) (by simpa only [Real.rpow_one] using hM) d
    rw [show (fun x => ENNReal.ofReal (Q x)) =
      (fun x => ENNReal.ofReal ((∏ j ∈ Finset.range d, A j x) ^ (1:ℝ))) by
        funext x; simp [Q,pref]]
    rw [hprod]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  let Qw : (Fin d → ℝ) → ℝ := fun x => ∏ j : Fin d, x j
  have hQw : Measurable Qw := Finset.measurable_prod _ (fun j _ => measurable_pi_apply j)
  have hQcomp : Qw ∘ W = Q := by
    funext x
    simpa only [Qw,W,Q,pref,Function.comp_apply,Nat.zero_add] using
      (Fin.prod_univ_eq_prod_range (fun j => A j x) d)
  have hIndW : IndepFun Zd W μ := right_edge_independent A hA hi c d
  have hInd : IndepFun Q (Zd-1) μ := by
    have ht := hIndW.symm.comp hQw (measurable_id.sub_const (1:ℝ))
    change IndepFun (Qw ∘ W) (fun x => Zd x - 1) μ at ht
    rw [hQcomp] at ht
    exact ht
  have hZi : Integrable (Zd-1) μ := hZd.sub (integrable_const _)
  have hprod : Integrable (Q*(Zd-1)) μ := hInd.integrable_mul hQi hZi
  have hCeq : Z0 - Q*(Zd-1) =ᵐ[μ] C := hdiff.mono fun x hx => by
    change Z0 x - C x = Q x * (Zd x - 1) at hx
    change Z0 x - Q x * (Zd x - 1) = C x
    linarith only [hx]
  have hCi : Integrable C μ := (hZ0.sub hprod).congr hCeq
  let mZ : MeasurableSpace Ω := MeasurableSpace.comap Zd inferInstance
  let : MeasurableSpace Ω := mΩ
  have hmZ : mZ ≤ mΩ := hZdM.comap_le
  have hZprime : StronglyMeasurable[mZ] (Zd-1) :=
    ((comap_measurable Zd).sub_const (1:ℝ)).stronglyMeasurable
  have hMean : (∫ x, (Zd-1) x ∂μ) = 0 := by
    change (∫ x, Zd x - 1 ∂μ) = 0
    rw [integral_sub (show Integrable Zd μ from hZd) (integrable_const _),
      show (∫ x, Zd x ∂μ) = 1 from hZd1]
    simp
  have hZcond : μ[Zd-1 | m] =ᵐ[μ] (0 : Ω → ℝ) := by
    change μ[Zd-1 | m] =ᵐ[μ] (fun _ => 0)
    simpa only [hMean] using condExp_indep_eq hmZ hm hZprime hIndW
  have hpull := condExp_mul_of_stronglyMeasurable_left hQm.stronglyMeasurable hprod hZi
  have hdiff' : Z0 =ᵐ[μ] C + Q*(Zd-1) := hdiff.mono fun x hx => by
    change Z0 x - C x = Q x * (Zd x - 1) at hx
    change Z0 x = C x + Q x * (Zd x - 1)
    linarith only [hx]
  refine (condExp_congr_ae hdiff').trans ((condExp_add hCi hprod m).trans ?_)
  rw [condExp_of_stronglyMeasurable hm hCm.stronglyMeasurable hCi]
  filter_upwards [hpull,hZcond] with x hpx hzx
  change (μ[Q*(Zd-1)|m]) x = Q x * (μ[Zd-1|m]) x at hpx
  change (μ[Zd-1|m]) x = 0 at hzx
  change C x + (μ[Q*(Zd-1)|m]) x = C x
  simp [hpx,hzx]

/-- Exact mixture of the length-l likelihood factors for l<d and the
capped mass Pr(L≥d) on length d, for the original geometric visit law. -/
theorem cap_geometric_density {Ω : Type*} (r : ℕ → Ω → ℝ)
    (q : ℝ) (d i : ℕ) (x : Ω) (hq : q ≠ 0) :
    cap (fun j w => q*r j w) ((1-q)/q) (d+1) i x =
      (∑ j ∈ Finset.range d,
        (1-q)*q^j * ∏ k ∈ Finset.range (j+1), r (i+k) x) +
      q^d * ∏ k ∈ Finset.range (d+1), r (i+k) x := by
  induction d generalizing i with
  | zero =>
    simp [cap]
    field_simp; ring
  | succ d ih =>
    rw [cap,ih (i+1),Finset.sum_range_succ']
    have hp (j : ℕ) : (∏ k ∈ Finset.range (j+2), r (i+k) x) =
        r i x * (∏ k ∈ Finset.range (j+1), r (i+1+k) x) := by
      rw [show j+2 = (j+1)+1 by omega,Finset.prod_range_succ']
      simp only [Nat.add_zero]
      rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro k _
      rw [show i+(k+1)=i+1+k by omega]
    simp_rw [hp,pow_succ]
    have hs :
        ∑ j ∈ Finset.range d,
          (1-q)*(q^j*q)*(r i x * ∏ k ∈ Finset.range (j+1), r (i+1+k) x) =
        q*r i x*(∑ j ∈ Finset.range d,
          (1-q)*q^j * ∏ k ∈ Finset.range (j+1), r (i+1+k) x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hs]
    simp only [pow_zero,mul_one]
    rw [show (∏ k ∈ Finset.range (0+1), r (i+k) x) = r i x by simp]
    field_simp; ring

end
end RareActualCappedVisit
