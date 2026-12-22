module

public import ExcursionActualRenewalSeries
public import ExcursionAffineDistribution
public import ExcursionForcing

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ExcursionRenewalEquation
open ExcursionPerpetuityAtRoot

theorem iid_forcing_mass {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A ρ) (hd : ∀ n, Measure.map (A n) ρ = Measure.map (A 0) ρ)
    (hnot : ¬ (A 0 =ᵐ[ρ] fun _ => (1 : ℝ)))
    {κ : ℝ} (hk : 0 < κ) (hkI : Integrable (fun x => (A 0 x)^κ) ρ)
    (hroot : (∫ x, (A 0 x)^κ ∂ρ) = 1) :
    (∫⁻ z, forcing (actualMultiplier ρ A) (actualPerpetuityLaw ρ A) κ z ∂volume) =
      ENNReal.ofReal ((∫ x, ExcursionIncrement.inc κ (perpetuity A x - 1) ∂ρ)/κ) := by
  let B : Ω → ℝ := perpetuity (fun i => A (i+1))
  let X : Ω → ℝ := fun x => A 0 x * B x
  have hB : Measurable B := ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval (fun i => hA (i+1)))
  have hX : Measurable X := (hA 0).mul hB
  have hnX (x : Ω) : 0 ≤ X x :=
    mul_nonneg (hn 0 x) (tsum_nonneg fun _ => Finset.prod_nonneg fun i _ => hn (i+1) x)
  have hHX : ∀ᵐ x ∂ρ, perpetuity A x = 1 + X x :=
    ExcursionAffine.ae_affine_identity A hA hn hi hd hnot hk hkI hroot
  have hXint : Integrable (fun x => ExcursionIncrement.inc κ (X x)) ρ := by
    have hmeas : AEStronglyMeasurable (fun x => ExcursionIncrement.inc κ (X x)) ρ :=
      (((measurable_const.add hX).pow_const κ).sub (hX.pow_const κ)).aestronglyMeasurable
    rcases le_or_gt κ 1 with h | h
    · exact Integrable.of_bound hmeas 1 (ae_of_all _ fun x => by
        have hb := ExcursionIncrement.bounded_subcritical hk.le h (hnX x)
        simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2)
    · have hH := perpetuity_integrable_rpow A hA hn hi hd hnot (p := κ-1)
        (by linarith) (by linarith) hkI hroot
      apply (hH.const_mul κ).mono' hmeas
      filter_upwards [hHX] with x hx
      rw [hx, Real.norm_eq_abs, abs_of_nonneg (ExcursionIncrement.bounded_supercritical h.le (hnX x)).1]
      exact (ExcursionIncrement.bounded_supercritical h.le (hnX x)).2
  have hco : ∀ x, ((Real.toNNReal (A 0 x)):ℝ) = A 0 x :=
    fun x => Real.coe_toNNReal _ (hn 0 x)
  have hT : Measurable (fun x => Real.toNNReal (A 0 x)) := measurable_real_toNNReal.comp (hA 0)
  have hBT : Measure.map B ρ = actualPerpetuityLaw ρ A :=
    (ExcursionAffine.shift_law A hA hn hi hd hnot hk hkI hroot).symm
  have hprod : (actualMultiplier ρ A).prod (actualPerpetuityLaw ρ A) =
      Measure.map (fun x => (Real.toNNReal (A 0 x), B x)) ρ := by
    have hi0 := ExcursionAffine.head_indep_perpetuity_tail A hA hi
    have hto : Measurable (Real.toNNReal : ℝ → ℝ≥0) := measurable_real_toNNReal
    rw [← hBT]
    exact ((hi0.comp hto measurable_id).map_prod_eq_prod_map_map hT.aemeasurable hB.aemeasurable).symm
  have hf (z : ℝ) : forcing (actualMultiplier ρ A) (actualPerpetuityLaw ρ A) κ z =
      ENNReal.ofReal (Real.exp (κ*z)) * ρ {x | X x ≤ Real.exp z ∧ Real.exp z < X x+1} := by
    rw [forcing, hprod]
    have hp : Measurable (fun q : ℝ≥0 × ℝ => (q.1:ℝ)*q.2) :=
      (measurable_subtype_coe.comp measurable_fst).mul measurable_snd
    rw [Measure.map_apply (hT.prodMk hB)
      (show MeasurableSet (slab z) from (measurableSet_le hp measurable_const).inter
        (measurableSet_lt measurable_const (measurable_const.add hp)))]
    congr 2
    ext x
    change (↑(A 0 x).toNNReal * B x ≤ Real.exp z ∧ Real.exp z < 1 + ↑(A 0 x).toNNReal * B x) ↔
      X x ≤ Real.exp z ∧ Real.exp z < X x+1
    simp [hco, X, add_comm]
  simp_rw [hf]
  rw [ExcursionForcing.forcing_integral_mass_log ρ X hX hnX hk hXint]
  congr 2
  apply integral_congr_ae
  filter_upwards [hHX] with x hx
  rw [hx, show 1 + X x - 1 = X x by ring, ExcursionIncrement.inc]

end ExcursionRenewalEquation
