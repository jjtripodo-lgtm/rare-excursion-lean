module

public import ExcursionManuscriptCoupling
public import ExcursionNonlinearCap

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
noncomputable section
open Classical
namespace ExcursionActualIntegerCap
open ExcursionManuscriptCoupling ExcursionNonlinearStationary ExcursionPerpetuityAtRoot

theorem actual_cap_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {k : ℕ} (hk : 0 < k)
    (hki : Integrable (fun x => (A 0 x)^(k:ℝ)) μ)
    (hroot : (∫ x, (A 0 x)^(k:ℝ) ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c)) :
    let Δ := ∫ x, ExcursionIncrement.inc (k:ℝ) (perpetuity A x-1) ∂μ
    let L := fun x => (A 0 x)^(k:ℝ) * Real.log (A 0 x)
    Tendsto (fun t => (∫ x, (min (stationaryY A t x) 1)^k ∂μ) /
      (t^(k:ℝ)*Real.log t⁻¹)) (𝓝[>] 0)
      (𝓝 ((k:ℝ) * (if Integrable L μ then Δ / ((k:ℝ) * ∫ x, L x ∂μ) else 0))) := by
  classical
  dsimp only
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  let p : ℝ := 3*(k:ℝ)/4
  have hp0 : 0 < p := by dsimp [p]; linarith
  have hp : (k:ℝ)/2 < p := by dsimp [p]; linarith
  have hpk : p < (k:ℝ) := by dsimp [p]; linarith
  obtain ⟨mX,hX,hinputs⟩ := actual_scalar_inputs μ A hA ha hi hd hnot hk0 hp0 hpk hki hroot
  obtain ⟨K,hK⟩ := manuscript_lemma_one μ A hA ha hi hd hnot hk0 hp hpk hki hroot hna
  obtain ⟨test,B,hB,hBtail⟩ := ExcursionRenewalEquation.iid_power_tail_and_uniform_bound
    A hA ha hi hd hnot hk0 hki hroot hna
  let Y : ℝ → Ω → ℝ := fun t x => if t ∈ Ioc (0:ℝ) 1 then stationaryY A t x else t*tailX A x
  have hYm : ∀ t, Measurable (Y t) := by
    intro t
    by_cases ht : t ∈ Ioc (0:ℝ) 1
    · simpa only [Y,ite_eq_left ht,stationaryY] using (limit_measurable (⟨ht.1.le,ht.2⟩ : t ∈ Icc (0:ℝ) 1)
        (fun i => A (i+1)) (fun i => hA (i+1)) (fun i => ha (i+1)))
    · simpa only [Y,ite_eq_right ht] using (show Measurable (fun x => t*tailX A x) from measurable_const.mul mX)
  have hYn : ∀ t > 0, ∀ᵐ x ∂μ, 0 ≤ Y t x ∧ Y t x ≤ t*tailX A x := by
    intro t ht0
    by_cases ht : t ∈ Ioc (0:ℝ) 1
    · have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
      filter_upwards [(hinputs t ht').1] with x hx
      simpa only [Y,ite_eq_left ht,stationaryY] using And.intro
        (limit_nonneg ht' (fun i => A (i+1) x) (fun i => ha (i+1) x)) hx
    · filter_upwards [hX] with x hx
      simp only [Y,ite_eq_right ht,le_refl, and_true]
      exact mul_nonneg ht0.le hx
  have hD : ∀ t > 0, Integrable (fun x => |t*tailX A x-Y t x|^p) μ := by
    intro t ht0
    by_cases ht : t ∈ Ioc (0:ℝ) 1
    · apply (hinputs t ⟨ht.1.le,ht.2⟩).2.mono'
        ((show Measurable (fun x => |t*tailX A x - Y t x|^p) by fun_prop).aestronglyMeasurable)
      filter_upwards [hYn t ht0] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (sub_nonneg.mpr hx.2)]
      exact Real.rpow_le_rpow (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1) hp0.le
    · simpa only [Y,ite_eq_right ht,sub_self,abs_zero,Real.zero_rpow hp0.ne'] using (show Integrable (fun _ : Ω => (0:ℝ)) μ from integrable_zero Ω ℝ μ)
  have hD' : ∀ t > 0, (∫ x, |t*tailX A x - Y t x|^p ∂μ) ≤ max K 0 * t^(k:ℝ) := by
    intro t ht0
    by_cases ht : t ∈ Ioc (0:ℝ) 1
    · simpa only [Y,ite_eq_left ht,abs_sub_comm (t*tailX A _) (stationaryY A t _)] using
        (hK t ht).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.rpow_nonneg ht0.le _))
    · simp only [Y,ite_eq_right ht,sub_self,abs_zero,Real.zero_rpow hp0.ne',integral_zero]
      exact mul_nonneg (le_max_right K 0) (Real.rpow_nonneg ht0.le _)
  have hmap := ExcursionAffine.shift_law A hA ha hi hd hnot hk0 hki hroot
  have hmA : Measurable (perpetuity A) :=
    ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval hA)
  have hmB : Measurable (perpetuity (fun i => A (i+1))) :=
    ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval (fun i => hA (i+1)))
  have htailEq (y : ℝ) :
      μ {x | y < perpetuity A x-1} = μ {x | y < tailX A x} := by
    have he := congrArg (fun ν : Measure ℝ => ν (Ioi (y+1))) hmap
    rw [Measure.map_apply hmA measurableSet_Ioi, Measure.map_apply hmB measurableSet_Ioi] at he
    convert he using 1 <;> congr 1 <;> ext x <;> change y < _ - 1 ↔ y+1 < _ <;> exact lt_sub_iff_add_lt
  have hBtail' : ∀ y > 0, (μ {x | y < tailX A x}).toReal ≤ B/y^(k:ℝ) := by
    intro y hy
    rw [← htailEq]
    exact hBtail y hy
  have test' := test.congr (fun y => congrArg (fun u : ℝ≥0∞ => y^(k:ℝ) * u.toReal) (htailEq y))
  have eventually_window : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t h0 h1
    exact ⟨h0,h1.le⟩
  have hjoin := if hp1 : p ≤ 1 then
    ExcursionNonlinearCap.coupled_integer_cap_limit_small_p μ (tailX A) Y mX hX hYm hYn hk
      hp0 hp1 test' hD hD'
    else by
      have hp1' : 1 < p := lt_of_not_ge hp1
      have hq := Real.HolderConjugate.conjExponent hp1'
      have hk1 : 1 ≤ k := hk
      have he : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
      have hr : (k:ℝ) < (k-1:ℕ)*p.conjExponent := by
        rw [he, Real.conjExponent, ← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hp1')]
        nlinarith
      exact ExcursionNonlinearCap.coupled_integer_cap_limit μ (tailX A) Y mX hX hYm hYn hk
        hq hr hBtail' test' hD hD'
  apply hjoin.congr'
  filter_upwards [eventually_window] with t ht
  simp only [Y,ite_eq_left ht,ExcursionNonlinearCap.clip]
end ExcursionActualIntegerCap
