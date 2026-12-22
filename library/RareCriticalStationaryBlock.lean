module

public import RareTriangularLocal
public import RareHeavyStationaryBlock
public import RareCriticalActualEarly

@[expose] public section

open Filter Set
open scoped Topology BigOperators
namespace RareCriticalActualDeletion

/-- The scheduling-to-block join. This is a reduction: the moving-depth limits alone
do not control fixed early terms, so the latter are explicitly required here. -/
theorem block_of_scheduled_critical_increments
    (U : ℝ → ℕ → ℂ) (B : ℝ → ℕ) (C : ℂ)
    (hzero : ∀ a, U a 0=0)
    (hB : Tendsto B (𝓝[>] (0:ℝ)) atTop)
    (hschedule : ∀ N : ℝ → ℕ, Tendsto N (𝓝[>] (0:ℝ)) atTop →
      (∀ᶠ a in 𝓝[>] (0:ℝ), N a≤B a) →
      Tendsto (fun a => (RareCriticalInnovation.ρ a)⁻¹ • (U a (N a+1)-U a (N a))) (𝓝[>] (0:ℝ)) (𝓝 C))
    (hfixed : ∀ j, ∃ M : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ),
      ‖(RareCriticalInnovation.ρ a)⁻¹ • (U a (j+1)-U a j)-C‖ ≤ M) :
    Tendsto (fun a => ((RareCriticalInnovation.ρ a)⁻¹ • U a (B a))/(B a:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 C) := by
  let F (a : ℝ) (j : ℕ) := (RareCriticalInnovation.ρ a)⁻¹ • (U a (j+1)-U a j)
  have hj := RareSchedule.joint_of_schedules (fun p => F p.1 p.2) C B hB hschedule
  have ht := RareTriangularAverage.triangular_locally_bounded _ F B C hj hB hfixed
  apply ht.congr'
  exact Eventually.of_forall (fun a => by
    dsimp [F]
    have htels (n : ℕ) : (∑ j ∈ Finset.range n, (U a (j+1)-U a j)) = U a n := by
      induction n with
      | zero => simp [hzero]
      | succ n ih => rw [Finset.sum_range_succ, ih]; abel
    rw [← Finset.mul_sum, htels])

end RareCriticalActualDeletion
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators
noncomputable section
namespace RareCriticalActualDeletion
open RareRawStationaryBlock RareBlockCharacteristic ExcursionPerpetuityAtRoot
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

-- Bounded budget for elaborating the two original-word analytical endpoints.
set_option maxHeartbeats 600000 in
theorem actual_stationary_block_critical
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hi : iIndepFun A μ) (hne : ¬ A 0 =ᵐ[μ] fun _ => (1:ℝ))
    {q H : ℝ} (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (hIA : ∀ n, Integrable (A n) μ)
    (hkI : Integrable (fun w => (A 0 w)^(2:ℝ)) μ) (hroot : (∫ w, (A 0 w)^(2:ℝ) ∂μ)=1)
    (hna : ∀ b : ℝ, 0 < b → ¬ (∀ᵐ w ∂μ,
      0 < A 0 w → Real.log (A 0 w) ∈ AddSubgroup.zmultiples b))
    (hm : Integrable (fun w => (A 0 w)^(2:ℝ)*Real.log (A 0 w)) μ)
    (u h : J → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H)
    :
    let c := (1-q)/q
    let X := fun w => perpetuity A w-1
    let Δ := ∫ w, ExcursionIncrement.inc 2 (X w) ∂μ
    let M := ∫ w, (A 0 w)^(2:ℝ)*Real.log (A 0 w) ∂μ
    let U := fun (a : ℝ) n => ∫ w, test u h (a*block c 0 n (fun j => A j w)) ∂μ
    Tendsto (fun a : ℝ => ((RareCriticalInnovation.ρ a)⁻¹ • U a (RareBlockBudgets.block a))/(RareBlockBudgets.block a:ℂ))
      (𝓝[>] (0:ℝ))
      (𝓝 (((c^(2:ℝ)*Δ^2)/(2*M)) • test₂ u h 0)) := by
  dsimp only
  let c := (1-q)/q
  let U := fun (a : ℝ) n => ∫ w, test u h (a*block c 0 n (fun j => A j w)) ∂μ
  have z (a : ℝ) : U a 0=0 := by
    simp [U,block,(gaussian_coefficient u h).1]
  let X := fun w => perpetuity A w-1
  let Δ := ∫ w, ExcursionIncrement.inc 2 (X w) ∂μ
  let M := ∫ w, (A 0 w)^(2:ℝ)*Real.log (A 0 w) ∂μ
  let C : ℂ := ((c^(2:ℝ)*Δ^2)/(2*M)) • test₂ u h 0
  apply block_of_scheduled_critical_increments U RareBlockBudgets.block C z RareHeavyActualDeletion.manuscript_depth_diverges
  · exact fun N hN hNB => normalized_critical_increment μ A hA hn hd hi hne hq0 hq1 hqM hIA hkI
      hroot hna hm u h hH hh N hN hNB
  · intro j
    have hj : ∀ᶠ a in 𝓝[>] (0:ℝ), j ≤ RareBlockBudgets.block a :=
      RareHeavyActualDeletion.manuscript_depth_diverges.eventually (eventually_ge_atTop j)
    obtain ⟨D,hD⟩ := RareCriticalActualEarly.normalized_critical_early_uniform μ A hA hn hd hi hne hq0 hq1
      hqM hIA hkI hroot hna hm u h hH hh (fun _ => j) hj
    refine ⟨D+‖C‖,?_⟩
    filter_upwards [hD] with a ha
    have hD₀ : ‖(RareCriticalInnovation.ρ a)⁻¹ • (U a (j+1)-U a j)‖ ≤ D := ha
    exact (norm_sub_le ((RareCriticalInnovation.ρ a)⁻¹ • (U a (j+1)-U a j)) C).trans (add_le_add_left hD₀ ‖C‖)
end RareCriticalActualDeletion
