module

public import RarePaddedAffineComparison
public import RareScheduledAffineEvent

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators
namespace RareAncillaryPadding

/-- Independent null padding preserves each observed factor exactly. Its
joint error against independent stationary affine factors is controlled by
the sum of the physical cap replacement bounds. -/
theorem padded_product {Y I : Type*} [MeasurableSpace Y] [Fintype I] (μ : Measure Y)
    [IsProbabilityMeasure μ] (r : Y → ℝ) (mr : Measurable r) (hr : ∀ y, 0≤r y)
    (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    {a q : ℝ} (ha : 0≤a) (hq : 0<q) (hq1 : q<1) (d : ℕ)
    (n : I → ℕ) (G : I → Finset ℕ) (y₀ : Y) (hfit : ∀ i j, j∈G i → j+(d+1)≤n i)
    (hsmall : ∀ i, ((G i).card:ℝ)*a≤1/2) 
    (S : Set (I → ℕ → Y)) (mS : MeasurableSet S) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let M (i : I) := (Measure.pi (fun _ : Fin (n i) => μ)).withDensity
      (fun y => ENNReal.ofReal (affine r a q (n i) d (G i) y₀ y))
    |((Measure.pi (fun i => (M i).prod P)).map
        (fun x i => append (n i) (x i))).real S -
      (Measure.pi (fun i => P.withDensity (fun w => ENNReal.ofReal (stationaryAffine r a q (G i) w)))).real S|
      ≤ 2*Real.sqrt (∑ i, 2*((G i).card:ℝ)*a*q^(d+1)) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let M (i : I) := (Measure.pi (fun _ : Fin (n i) => μ)).withDensity
    (fun y => ENNReal.ofReal (affine r a q (n i) d (G i) y₀ y))
  let U (i : I) (w : ℕ → Y) := affine r a q (n i) d (G i) y₀ (RareGroupLikelihood.observedPrefix (n i) w)
  let V (i : I) := stationaryAffine r a q (G i)
  have h (i : I) := padded_affine_factor μ r mr hr ir h1 ha hq hq1 (n i) d (G i) y₀ (hfit i) (hsmall i)
  have hp (i : I) : IsProbabilityMeasure (P.withDensity (fun w => ENNReal.ofReal (U i w))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (h i).2.1 (ae_of_all _ (h i).2.2.1),
      (h i).2.2.2.1,ENNReal.ofReal_one]⟩
  let (i : I) : IsProbabilityMeasure (((M i).prod P).map (append (n i))) := by
    rw [(h i).1]
    exact hp i
  have e : (Measure.pi (fun i => (M i).prod P)).map
      (fun x i => append (n i) (x i)) =
      Measure.pi (fun i => P.withDensity (fun w => ENNReal.ofReal (U i w))) := by
    rw [Measure.pi_map_pi (fun i => (append_measurable (n i)).aemeasurable)]
    congr
    funext i
    exact (h i).1
  change |((Measure.pi (fun i => (M i).prod P)).map
        (fun x i => append (n i) (x i))).real S -
      (Measure.pi (fun i => P.withDensity (fun w => ENNReal.ofReal (V i w)))).real S| ≤ _
  rw [e]
  have H := RareDensityLift.event_bound_product_signed_error (fun _ : I => P) U V
    (fun i => (h i).2.1) (fun i => (h i).2.2.2.2.1)
    (fun i => (h i).2.2.1) (fun i => (h i).2.2.2.2.2.1)
    (fun i => (h i).2.2.2.1) (fun i => (h i).2.2.2.2.2.2.1) S mS
  refine H.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
  exact Finset.sum_le_sum fun i _ => (h i).2.2.2.2.2.2.2

/-- Projection of the lifted finite densities produces exactly the product of their
finite word marginals. The deterministic decoder does not depend on h. -/
theorem projected_lift_product {Y I : Type*} [MeasurableSpace Y] [Fintype I]
    (μ : Measure Y) [IsProbabilityMeasure μ]
    (n : I → ℕ) (f : ∀ i, (Fin (n i) → Y) → ℝ≥0∞) (mf : ∀ i, Measurable (f i))
    [hF : ∀ i, SigmaFinite ((Measure.pi (fun _ : Fin (n i) => μ)).withDensity (f i))] :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    (Measure.pi (fun i => P.withDensity (f i ∘ RareGroupLikelihood.observedPrefix (n i)))).map
      (fun x i => RareGroupLikelihood.observedPrefix (n i) (x i)) =
      Measure.pi (fun i => (Measure.pi (fun _ : Fin (n i) => μ)).withDensity (f i)) := by
  dsimp only
  have e (i : I) := RareDensityLift.map_density_comp (RareGroupLikelihood.observedPrefix_law μ (n i)) _ (mf i)
  let (i : I) : SigmaFinite (((Measure.infinitePi (fun _ : ℕ => μ)).withDensity
    (f i ∘ RareGroupLikelihood.observedPrefix (n i))).map (RareGroupLikelihood.observedPrefix (n i))) := by
    rw [e i]
    exact hF i
  rw [Measure.pi_map_pi (fun i => (RareGroupLikelihood.observedPrefix_law μ (n i)).measurable.aemeasurable)]
  congr
  funext i
  exact RareDensityLift.map_density_comp (RareGroupLikelihood.observedPrefix_law μ (n i)) _ (mf i)
end RareAncillaryPadding
