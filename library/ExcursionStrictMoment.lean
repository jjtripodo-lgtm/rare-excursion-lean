module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory
namespace ExcursionStrictMoment

/-- A genuine nonconstant nonnegative multiplier at a positive moment root has
a strictly contracting moment at every intermediate positive order. -/
theorem subroot {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Ω → ℝ) (hA : Measurable A)
    (hn : ∀ x, 0 ≤ A x) (hnot : ¬ (A =ᵐ[μ] fun _ => (1 : ℝ)))
    {p k : ℝ} (hp : 0 < p) (hpk : p < k)
    (hkI : Integrable (fun x => (A x)^k) μ)
    (hroot : (∫ x, (A x)^k ∂μ) = 1) :
    Integrable (fun x => (A x)^p) μ ∧ (∫ x, (A x)^p ∂μ) < 1 := by
  have hk : 0 < k := hp.trans hpk
  let q := p/k
  have hq0 : 0 < q := div_pos hp hk
  have hq1 : q < 1 := (div_lt_one hk).2 hpk
  have hbase (x) : ((A x)^k)^q = (A x)^p := by
    rw [← Real.rpow_mul (hn x), show k*q = p by dsimp [q]; field_simp]
  let B : Ω → ℝ := fun x => 1 + q*((A x)^k-1)
  have hBI : Integrable B μ := (integrable_const 1).add ((hkI.sub (integrable_const 1)).const_mul q)
  have hle (x) : (A x)^p ≤ B x := by
    have h := rpow_one_add_le_one_add_mul_self
      (s := (A x)^k-1) (by linarith [Real.rpow_nonneg (hn x) k]) hq0.le hq1.le
    rwa [show 1 + ((A x)^k - 1) = (A x)^k by ring, hbase] at h
  have hstrict (x) (hne : A x ≠ 1) : (A x)^p < B x := by
    have hn' : (A x)^k ≠ 1 := by
      rcases lt_or_gt_of_ne hne with h | h
      · simpa only [Real.one_rpow] using (Real.rpow_lt_rpow (hn x) h hk).ne
      · simpa only [Real.one_rpow] using (Real.rpow_lt_rpow zero_le_one h hk).ne'
    have h := rpow_one_add_lt_one_add_mul_self (s := (A x)^k-1)
      (by linarith [Real.rpow_nonneg (hn x) k]) (sub_ne_zero.mpr hn') hq0 hq1
    rwa [show 1 + ((A x)^k - 1) = (A x)^k by ring, hbase] at h
  have hpI : Integrable (fun x => (A x)^p) μ := by
    apply hBI.mono'
    · exact ((Real.continuous_rpow_const hp.le).measurable.comp hA).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hn x) p)]
        exact hle x
  refine ⟨hpI, ?_⟩
  have hB : (∫ x, B x ∂μ) = 1 := by
    unfold B
    rw [integral_add (integrable_const (1 : ℝ)) (show Integrable (fun x => q * (A x ^ k - 1)) μ from (hkI.sub (integrable_const 1)).const_mul q),
      integral_const_mul, integral_sub hkI (integrable_const 1), hroot]
    simp
  have hleI : (∫ x, (A x)^p ∂μ) ≤ ∫ x, B x ∂μ := integral_mono hpI hBI hle
  rw [← hB]
  apply lt_of_le_of_ne hleI
  intro he
  apply hnot
  filter_upwards [(integral_eq_iff_of_ae_le hpI hBI (Filter.Eventually.of_forall hle)).mp he] with x hx
  by_contra hn'
  exact (hstrict x hn').ne hx

end ExcursionStrictMoment
