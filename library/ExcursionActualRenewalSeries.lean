module

public import ExcursionTiltedLogJoin
public import ExcursionAffineDistribution

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
namespace ExcursionRenewalEquation
open ExcursionHarmonicEnergy ExcursionPerpetuityAtRoot
noncomputable section

def actualMultiplier {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Ω → ℝ) :=
  Measure.map (fun x => Real.toNNReal (A 0 x)) μ

def actualPerpetuityLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Ω → ℝ) :=
  Measure.map (perpetuity A) μ

theorem actual_iid_renewal_series {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A ρ) (hd : ∀ n, Measure.map (A n) ρ = Measure.map (A 0) ρ)
    (hnot : ¬ (A 0 =ᵐ[ρ] fun _ => (1 : ℝ)))
    {κ : ℝ} (hk : 0 < κ) (hkI : Integrable (fun x => (A 0 x)^κ) ρ)
    (hroot : (∫ x, (A 0 x)^κ ∂ρ) = 1) (z : ℝ) :
    scaled (actualPerpetuityLaw ρ A) κ z =
      convolutionAt (Measure.sum (convolutionPowers (tiltedLog (actualMultiplier ρ A) κ)))
        (forcing (actualMultiplier ρ A) (actualPerpetuityLaw ρ A) κ) z := by
  let p := κ / 2
  have hp : 0 < p := by dsimp [p]; linarith
  have hpk : p < κ := by dsimp [p]; linarith
  let ν := actualMultiplier ρ A
  let μ := actualPerpetuityLaw ρ A
  have hmH : Measurable (perpetuity A) :=
    ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval hA)
  have hmA : Measurable (fun x => Real.toNNReal (A 0 x)) := measurable_real_toNNReal.comp (hA 0)
  have hco : (fun x => ((Real.toNNReal (A 0 x)):ℝ)) = A 0 :=
    funext fun x => Real.coe_toNNReal _ (hn _ _)
  have hcoe : Measurable ((↑) : ℝ≥0 → ℝ) := measurable_subtype_coe
  have hν : Measure.map ((↑) : ℝ≥0 → ℝ) ν = Measure.map (A 0) ρ := by
    dsimp [ν, actualMultiplier]
    rw [Measure.map_map hcoe hmA]
    exact congrArg (fun f => Measure.map f ρ) hco
  have : IsProbabilityMeasure ν := by
    constructor
    change Measure.map _ ρ univ = 1
    rw [Measure.map_apply hmA MeasurableSet.univ, preimage_univ, measure_univ]
  have : IsProbabilityMeasure μ := by
    constructor
    change Measure.map _ ρ univ = 1
    rw [Measure.map_apply hmH MeasurableSet.univ, preimage_univ, measure_univ]
  have hpos : ∀ x, 0 ≤ perpetuity A x :=
    fun x => tsum_nonneg (fun n => Finset.prod_nonneg (fun i _ => hn i x))
  have hsub := ExcursionStrictMoment.subroot (A 0) (hA 0) (hn 0) hnot hp hpk hkI hroot
  have hl (r : ℝ) (hI : Integrable (fun x => (A 0 x)^r) ρ) :
      (∫⁻ a, density r a ∂ν) = ENNReal.ofReal (∫ x, (A 0 x)^r ∂ρ) := by
    change (∫⁻ a, density r a ∂Measure.map (fun x => Real.toNNReal (A 0 x)) ρ) = _
    rw [lintegral_map (density_meas r) hmA, ofReal_integral_eq_lintegral_ofReal hI]
    · apply lintegral_congr
      intro x
      exact congrArg (fun y : ℝ => ENNReal.ofReal (y^r)) (congrFun hco x)
    · exact ae_of_all _ (fun x => Real.rpow_nonneg (hn 0 x) _)
  have hkL : (∫⁻ a, density κ a ∂ν) = 1 := by rw [hl κ hkI, hroot, ENNReal.ofReal_one]
  have hpL : (∫⁻ a, density p a ∂ν) < 1 := by rw [hl p hsub.1, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 hsub.2
  have hH := perpetuity_integrable_rpow A hA hn hi hd hnot hp hpk hkI hroot
  have hpM : Integrable (fun x : ℝ => x^p) μ :=
    (integrable_map_measure ((measurable_id.pow_const p).aestronglyMeasurable)
      hmH.aemeasurable).2 hH
  have hposM : ∀ᵐ x ∂μ, 0 ≤ x :=
    (ae_map_iff hmH.aemeasurable (measurableSet_le measurable_const measurable_id)).2 (ae_of_all _ hpos)
  have hfix : Measure.map (fun q : ℝ≥0 × ℝ => 1+(q.1:ℝ)*q.2) (ν.prod μ) = μ := by
    have h1 : Measurable (fun q : ℝ × ℝ => 1+q.1*q.2) :=
      measurable_const.add (measurable_fst.mul measurable_snd)
    have h2 : Measurable (Prod.map ((↑) : ℝ≥0 → ℝ) (id : ℝ → ℝ)) :=
      measurable_subtype_coe.prodMap measurable_id
    change Measure.map ((fun q : ℝ × ℝ => 1+q.1*q.2) ∘ Prod.map ((↑) : ℝ≥0 → ℝ) (id : ℝ → ℝ)) (ν.prod μ) = μ
    rw [← Measure.map_map h1 h2, ← Measure.map_prod_map ν μ hcoe measurable_id,
      hν, Measure.map_id]
    exact (ExcursionAffine.affine_distribution A hA hn hi hd hnot hk hkI hroot).symm
  exact renewal_series ν μ hp hpk hkL hpL hpM hposM hfix z

end
end ExcursionRenewalEquation
