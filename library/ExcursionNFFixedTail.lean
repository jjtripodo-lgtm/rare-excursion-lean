module

public import ExcursionNF
public import ExcursionActualIIDFixedDepth

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Classical
namespace ExcursionNF
open ExcursionManuscriptCoupling ExcursionPerpetuityAtRoot
open RareExcursionComposition

theorem fixed_depth_measure_with_tailX {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))) {κ : ℝ} (hk : 0 < κ)
    (hki : Integrable (fun x => (A 0 x)^κ) μ) (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (t : ℝ) (n : ℕ) :
    Measure.map (W A t n) (μ.prod μ) =
      Measure.map (fun z : Ω × Ω => forced (fun j => A j z.1) t
        (t*(perpetuity A z.2-1)) n) (μ.prod μ) := by
  let B : ℕ → Ω → ℝ := fun j => A (j+1)
  have hmA : Measurable (perpetuity A) :=
    ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval hA)
  have hmB : Measurable (perpetuity B) :=
    ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval (fun j => hA (j+1)))
  have hbmap : Measure.map (perpetuity B) μ = Measure.map (perpetuity A) μ :=
    (ExcursionAffine.shift_law A hA ha hi hd hnot hk hki hroot).symm
  let G : Ω × ℝ → ℝ := fun z => forced (fun j => A j z.1) t (t*(z.2-1)) n
  have hG : Measurable G := by
    dsimp only [G]
    induction n with
    | zero => exact measurable_const.mul (measurable_snd.sub measurable_const)
    | succ n ih =>
      exact (((hA n).comp measurable_fst).mul (measurable_const.add ih)).div
        (measurable_const.add ih)
  change (μ.prod μ).map (G ∘ Prod.map id (perpetuity B)) =
      (μ.prod μ).map (G ∘ Prod.map id (perpetuity A))
  have hm (C : Ω → ℝ) (hC : Measurable C) : Measurable (Prod.map (id : Ω → Ω) C) :=
    measurable_fst.prodMk (hC.comp measurable_snd)
  rw [← Measure.map_map hG (hm _ hmA), ← Measure.map_map hG (hm _ hmB),
    ← Measure.map_prod_map μ μ measurable_id hmA, ← Measure.map_prod_map μ μ measurable_id hmB, hbmap]

theorem actual_W_tail {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ i, Measurable (A i)) (ha : ∀ i x, 0 ≤ A i x)
    (hi : iIndepFun A μ) (hd : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))) {κ : ℝ} (hk : 0 < κ)
    (hki : Integrable (fun x => (A 0 x)^κ) μ) (hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c))
    (n : ℕ) (L : Filter I) [L.IsCountablyGenerated] (t : I → ℝ)
    (ht : Tendsto t L (𝓝 0)) (htp : ∀ᶠ i in L, 0 < t i) (x : ℝ) (hx : 0 < x) :
    let X := fun ω => perpetuity A ω - 1
    let Δ := ∫ ω, ExcursionIncrement.inc κ (X ω) ∂μ
    let logTilt := fun ω => (A 0 ω)^κ * Real.log (A 0 ω)
    let C := if Integrable logTilt μ then Δ / (κ * ∫ ω, logTilt ω ∂μ) else 0
    Tendsto (fun i => (t i)^(-κ)*((μ.prod μ) {z | x < W A (t i) n z}).toReal) L
      (𝓝 (∫ a, C*x^(-κ)*(max (RareExcursionComposition.prod (fun j => A j a) n -
        x*sum (fun j => A j a) n) 0)^κ ∂μ)) := by
  refine Filter.Tendsto.congr' (.of_forall fun i => ?_)
    (ExcursionMovingTail.actual_iid_fixed_depth_tail μ A hA ha hi hd hnot κ hk hki hroot hna
      n L t ht htp x hx)
  let F : Ω × Ω → ℝ := fun z => forced (fun j => A j z.1) (t i) (t i*(perpetuity A z.2-1)) n
  have hF : Measurable F := by
    dsimp only [F]
    induction n with
    | zero =>
      have hP : Measurable (perpetuity A) :=
        ExcursionAffine.measurable_perpetuity.comp (Measurable.of_eval hA)
      exact measurable_const.mul ((hP.comp measurable_snd).sub measurable_const)
    | succ m ih =>
      exact (((hA m).comp measurable_fst).mul (measurable_const.add ih)).div
        (measurable_const.add ih)
  have hmap := congrArg (fun ν : Measure ℝ => ν (Ioi x))
    (fixed_depth_measure_with_tailX μ A hA ha hi hd hnot hk hki hroot (t i) n)
  change (μ.prod μ).map (W A (t i) n) (Ioi x) = (μ.prod μ).map F (Ioi x) at hmap
  rw [Measure.map_apply (measurable_W A hA (t i) n) measurableSet_Ioi,
    Measure.map_apply hF measurableSet_Ioi] at hmap
  simpa only [F, Set.preimage, Set.mem_Ioi] using congrArg (fun a : ℝ≥0∞ => (t i)^(-κ)*a.toReal) hmap.symm

end ExcursionNF
