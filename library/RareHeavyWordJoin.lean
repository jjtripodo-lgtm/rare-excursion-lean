module

public import RareHeavyWordBounds

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators
noncomputable section
namespace RareHeavyWordJoin
open RareRawDeletionLaw RareRawBlock RareRawStationaryBlock RareHeavyWordBounds

variable {Ω : Type*} [MeasurableSpace Ω]

theorem rest_prefix_congr (c z : ℝ) (A B : ℕ → ℝ) (n : ℕ)
    (h : ∀ j<n, A j = B j) : rest c A z n = rest c B z n := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [prefix_forward_congr c z A B (i+1) (fun j hj => h j (by
    have hin := Finset.mem_range.mp hi
    omega))]

/-- Exact expected increment under the original unlabelled block law.
Integrability is invoked on the original sums, then inherited by the exact
product law. This does not assume integrations for an approximate block. -/
theorem actual_increment_expectation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ j, Measurable (A j)) (hi : iIndepFun A μ)
    (hd : ∀ j, Measure.map (A j) μ = Measure.map (A 0) μ)
    (hn : ∀ j w, 0 ≤ A j w) (q : ℝ≥0∞) (hq : q<1)
    (hm : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=q)
    (n : ℕ) (a c : ℝ) (g : ℝ → E) (mg : Measurable g)
    (hI : ∀ j, Integrable (fun w => g (a*block c 0 j (fun i => A i w))) μ) :
    let z := fun w => Z c 0 (fun j => A j w)
    let b := fun v => a*R c (fun j => A j v) n
    let t := fun v => T (fun j => A j v) n
    ((∫ w, g (a*block c 0 (n+1) (fun j => A j w)) ∂μ) -
      (∫ w, g (a*block c 0 n (fun j => A j w)) ∂μ)) =
      ∫ v, ∫ w, (g (b v + a*(z w*(1+t v)-1)) - g (b v + a*z w*t v)) ∂μ ∂μ := by
  dsimp only
  let z := fun w => Z c 0 (fun j => A j w)
  let y := fun v (j : Fin n) => A j v
  let P (w : Ω) := (block c 0 (n+1) (fun j => A j w), block c 0 n (fun j => A j w))
  let F (p : ℝ × (Fin n → ℝ)) :=
    (p.1-1+rest c (word n p.2) p.1 n,rest c (word n p.2) p.1 n)
  let G (p : ℝ × ℝ) := g (a*p.1)-g (a*p.2)
  have mP : Measurable P := ((measurable_block c 0 (n+1)).comp (Measurable.of_eval hA)).prodMk
    ((measurable_block c 0 n).comp (Measurable.of_eval hA))
  have mG : Measurable G := (mg.comp (measurable_fst.const_mul _)).sub (mg.comp (measurable_snd.const_mul _))
  have mz : Measurable z := (measurable_Z ..).comp (Measurable.of_eval hA)
  have my : Measurable y := Measurable.of_eval (fun j => hA j)
  have mr := measurable_rest_fin c n
  have mF : Measurable F := ((measurable_fst.sub_const 1).add mr).prodMk mr
  have hlaw := actual_block_pair_law μ A hA hi hd hn q hq hm n c
  change Measure.map P μ = Measure.map F ((Measure.map z μ).prod (Measure.map y μ)) at hlaw
  rw [Measure.map_prod_map μ μ mz my,Measure.map_map mF (mz.prodMap my)] at hlaw
  have hGI : Integrable (G ∘ (F ∘ Prod.map z y)) (μ.prod μ) := by
    apply (integrable_map_measure mG.aestronglyMeasurable (mF.comp (mz.prodMap my)).aemeasurable).1
    rw [← hlaw]
    exact (integrable_map_measure mG.aestronglyMeasurable mP.aemeasurable).2 ((hI (n+1)).sub (hI n))
  rw [← integral_sub (hI (n+1)) (hI n)]
  change (∫ w, G (P w) ∂μ) = _
  rw [← integral_map mP.aemeasurable mG.aestronglyMeasurable,hlaw,
    integral_map (mF.comp (mz.prodMap my)).aemeasurable mG.aestronglyMeasurable]
  change (∫ p, (G ∘ (F ∘ Prod.map z y)) p ∂μ.prod μ) = _
  rw [integral_prod_symm _ hGI]
  apply integral_congr_ae
  apply ae_of_all
  intro v
  apply integral_congr_ae
  apply ae_of_all
  intro w
  dsimp only [G, F, Function.comp_apply, Prod.map]
  have he : rest c (word n (y v)) (z w) n = rest c (fun j => A j v) (z w) n :=
    rest_prefix_congr c _ _ _ n (fun j hj => by simp [word,y,hj])
  rw [he]
  have H := block_increment g c a (fun j => A j v) (z w) n
  rw [H.1,H.2]

end RareHeavyWordJoin
end
