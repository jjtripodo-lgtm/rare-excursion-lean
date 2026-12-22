module

public import RareTriangularLocal
public import RareHeavyStationaryBlock
public import RareRegularActualEarly
public import RareRegularActualDeletion

@[expose] public section

open Filter Set
open scoped Topology BigOperators
namespace RareRegularActualDeletion

/-- The scheduling-to-block join. This is a reduction: the moving-depth limits alone
do not control fixed early terms, so the latter are explicitly required here. -/
theorem block_of_scheduled_regular_increments
    (U : ℝ → ℕ → ℂ) (B : ℝ → ℕ) (C : ℂ)
    (hzero : ∀ a, U a 0=0)
    (hB : Tendsto B (𝓝[>] (0:ℝ)) atTop)
    (hschedule : ∀ N : ℝ → ℕ, Tendsto N (𝓝[>] (0:ℝ)) atTop →
      (∀ᶠ a in 𝓝[>] (0:ℝ), N a≤B a) →
      Tendsto (fun a => (a^2)⁻¹ • (U a (N a+1)-U a (N a))) (𝓝[>] (0:ℝ)) (𝓝 C))
    (hfixed : ∀ j, ∃ M : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ),
      ‖(a^2)⁻¹ • (U a (j+1)-U a j)-C‖ ≤ M) :
    Tendsto (fun a => ((a^2)⁻¹ • U a (B a))/(B a:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 C) := by
  let F (a : ℝ) (j : ℕ) := (a^2)⁻¹ • (U a (j+1)-U a j)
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

end RareRegularActualDeletion
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators
noncomputable section
namespace RareRegularActualDeletion
open RareRawStationaryBlock RareBlockCharacteristic ExcursionPerpetuityAtRoot
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

-- Bounded budget for elaborating the two original-word analytical endpoints.
set_option maxHeartbeats 600000 in
theorem actual_stationary_block_regular
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hA : ∀ n, Measurable (A n)) (hn : ∀ n w, 0 ≤ A n w)
    (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hi : iIndepFun A μ)
    {q H : ℝ} (hq0 : 0<q) (hq1 : q<1)
    (hqM : ∀ n, (∫⁻ w, ENNReal.ofReal (A n w) ∂μ)=ENNReal.ofReal q)
    (hIA : ∀ n, Integrable (A n) μ)
    (hI₂ : Integrable (fun w => (A 0 w)^(2:ℝ)) μ)
    (hSub : (∫ w, (A 0 w)^(2:ℝ) ∂μ)<1)
    (u h : J → ℝ) (hH : 0 ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H)
    :
    let c := (1-q)/q
    let Z0 := fun w => Z c 0 (fun j => A j w)
    let V := ∫ w, (Z0 w-1)^2 ∂μ
    let U := fun (a : ℝ) n => ∫ w, test u h (a*block c 0 n (fun j => A j w)) ∂μ
    Tendsto (fun a : ℝ => ((a^2)⁻¹ • U a (RareBlockBudgets.block a))/(RareBlockBudgets.block a:ℂ))
      (𝓝[>] (0:ℝ))
      (𝓝 ((V*(q/(1-q)+1/2)) • test₂ u h 0)) := by
  dsimp only
  let c := (1-q)/q
  let U := fun (a : ℝ) n => ∫ w, test u h (a*block c 0 n (fun j => A j w)) ∂μ
  have z (a : ℝ) : U a 0=0 := by
    simp [U,block,(gaussian_coefficient u h).1]
  let V := ∫ w, (Z c 0 (fun j => A j w)-1)^2 ∂μ
  let C : ℂ := (V*(q/(1-q)+1/2)) • test₂ u h 0
  apply block_of_scheduled_regular_increments U RareBlockBudgets.block C z RareHeavyActualDeletion.manuscript_depth_diverges
  · exact fun N hN hNB => normalized_regular_increment μ A hA hn hd hi hq0 hq1 hqM hIA hI₂ hSub u h hH hh N hN hNB
  · intro j
    have hj : ∀ᶠ a in 𝓝[>] (0:ℝ), j ≤ RareBlockBudgets.block a :=
      RareHeavyActualDeletion.manuscript_depth_diverges.eventually (eventually_ge_atTop j)
    obtain ⟨D,hD⟩ := RareRegularActualEarly.normalized_regular_early μ A hA hn hd hi hq0 hq1
      hqM hIA hI₂ hSub u h hH hh (fun _ => j) hj
    refine ⟨D+‖C‖,?_⟩
    filter_upwards [hD] with a ha
    have hD₀ : ‖(a^2)⁻¹ • (U a (j+1)-U a j)‖ ≤ D := ha
    exact (norm_sub_le ((a^2)⁻¹ • (U a (j+1)-U a j)) C).trans (add_le_add_left hD₀ ‖C‖)
end RareRegularActualDeletion
