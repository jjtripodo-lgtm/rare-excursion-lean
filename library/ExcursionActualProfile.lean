module

public import ExcursionTiltedFiniteProfile
public import ExcursionInverseProfile
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace ExcursionActualProfile
open ExcursionTiltedFiniteProfile ExcursionPrefixReversal ExcursionInverseProfile

noncomputable def Z {Ω : Type*} (a : Ω → ℝ) (n : ℕ) (w : ℕ → Ω) : ℝ :=
  ∑ j ∈ Finset.range n, (∏ i ∈ Finset.range (j+1), a (w i))⁻¹

theorem Z_eq {Ω : Type*} (a : Ω → ℝ) (n : ℕ) (w : ℕ → Ω) :
    Z a n w = inversePrefixSum (fun i : Fin n => a (w i)) := by
  rw [Z, ← Fin.sum_univ_eq_sum_range, inversePrefixSum]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  symm
  apply Finset.prod_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
  · intro i _ k _ h
    exact Fin.ext h
  · intro i hi
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    refine ⟨⟨i, h.trans_lt j.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  · simp

theorem Z_nonneg {Ω : Type*} (a : Ω → ℝ) (ha : ∀ w, 0 ≤ a w)
    (n : ℕ) (w : ℕ → Ω) : 0 ≤ Z a n w :=
  Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => ha _)

theorem Z_monotone {Ω : Type*} (a : Ω → ℝ) (ha : ∀ w, 0 ≤ a w)
    (w : ℕ → Ω) : Monotone (fun n => Z a n w) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Z, Z, Finset.sum_range_succ]
  exact le_add_of_nonneg_right (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => ha _))

theorem Z_measurable {Ω : Type*} [MeasurableSpace Ω] (a : Ω → ℝ) (ma : Measurable a)
    (n : ℕ) : Measurable (Z a n) := by
  unfold Z
  fun_prop

theorem tilt_prefix_map {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)).map (fun w (i : Fin n) => w i) =
      Measure.pi (fun _ : Fin n => ν) := by
  have hind : iIndepFun (fun (i : ℕ) (w : ℕ → Ω) => w i)
      (Measure.infinitePi (fun _ : ℕ => ν)) :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  rw [iIndepFun.map_fun_eq_pi_map
    (fun i : Fin n => (measurable_pi_apply (i:ℕ)).aemeasurable)
    (hind.precomp Fin.val_injective)]
  simp only [Measure.infinitePi_map_eval]

noncomputable def kernelLimit {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (a : Ω → ℝ) (κ C x : ℝ) : ℝ :=
  ⨅ n, integralProfile (Measure.infinitePi (fun _ : ℕ => ν)) (Z a) κ C n (x⁻¹)

theorem kernelLimit_cont {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (a : Ω → ℝ) (ma : Measurable a) (ha : ∀ w, 0 ≤ a w)
    {κ C x : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hx : 0 < x) :
    ContinuousAt (kernelLimit ν a κ C) x := by
  obtain ⟨h, _⟩ := compact_profile (Measure.infinitePi (fun _ : ℕ => ν)) (Z a)
    (Z_measurable a ma) (Z_nonneg a ha) (Z_monotone a ha)
    (R := x⁻¹ + 1) hκ hC
  have hx' : 0 < x⁻¹ := inv_pos.mpr hx
  exact (h.continuousOn.continuousAt (Icc_mem_nhds hx' (lt_add_one _))).comp
    (continuousAt_id.inv₀ hx.ne')

theorem finite_to_infinite {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (a : Ω → ℝ) (ma : Measurable a)
    (n : ℕ) {κ C x : ℝ} (hκ : 0 ≤ κ) :
    C * (∫ w : Fin n → Ω, (max (x⁻¹-inversePrefixSum (fun j => a (w j))) 0)^κ
        ∂Measure.pi (fun _ => ν)) =
      integralProfile (Measure.infinitePi (fun _ : ℕ => ν)) (Z a) κ C n (x⁻¹) := by
  let f (w : Fin n → Ω) := (max (x⁻¹-inversePrefixSum (fun j => a (w j))) 0)^κ
  have mf : Measurable f := (Real.continuous_rpow_const hκ).measurable.comp
    ((measurable_const.sub (measurable_inversePrefixSum.comp
      (Measurable.of_eval fun _ => ma.comp (measurable_pi_apply _)))).max measurable_const)
  have mw : Measurable (fun (w : ℕ → Ω) (i : Fin n) => w i) :=
    Measurable.of_eval fun i => measurable_pi_apply (i:ℕ)
  unfold integralProfile
  change C * (∫ w, f w ∂Measure.pi (fun _ : Fin n => ν)) = _
  rw [← tilt_prefix_map ν n, integral_map mw.aemeasurable mf.aestronglyMeasurable]
  simp only [f, Z_eq]

theorem actual_profile_limit {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (A : ℕ → Ω → ℝ) (mA : ∀ j, Measurable (A j))
    (ha : ∀ j w, 0 ≤ A j w) (hi : iIndepFun A ρ)
    (hd : ∀ j, Measure.map (A j) ρ = Measure.map (A 0) ρ)
    {κ C x : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) (hx : 0 < x)
    (hI : Integrable (fun w => (A 0 w)^κ) ρ) (hroot : (∫ w, (A 0 w)^κ ∂ρ) = 1) :
    Tendsto (fun n => ∫ w, C*x^(-κ)*(max (RareExcursionComposition.prod (fun j => A j w) n -
      x*RareExcursionComposition.sum (fun j => A j w) n) 0)^κ ∂ρ) atTop
      (𝓝 (kernelLimit (tilt ρ (A 0) κ) (A 0) κ C x)) := by
  let ν := tilt ρ (A 0) κ
  have : IsProbabilityMeasure ν := tilt_prob ρ (A 0) (ha 0) hI hroot
  have he (n : ℕ) : (∫ w, C*x^(-κ)*(max (RareExcursionComposition.prod (fun j => A j w) n -
      x*RareExcursionComposition.sum (fun j => A j w) n) 0)^κ ∂ρ) =
      integralProfile (Measure.infinitePi (fun _ : ℕ => ν)) (Z (A 0)) κ C n (x⁻¹) :=
    (finite_profile ρ A mA ha hi hd n hκ hx hI hroot C).trans
      (finite_to_infinite ν (A 0) (mA 0) n (C := C) (x := x) hκ.le)
  simp_rw [he]
  have hx' : 0 ≤ x⁻¹ := inv_nonneg.mpr hx.le
  exact (compact_profile (Measure.infinitePi (fun _ : ℕ => ν)) (Z (A 0))
    (Z_measurable (A 0) (mA 0)) (Z_nonneg (A 0) (ha 0)) (Z_monotone (A 0) (ha 0))
    (R := x⁻¹) hκ.le hC).2 _ ⟨hx', le_rfl⟩

end ExcursionActualProfile
