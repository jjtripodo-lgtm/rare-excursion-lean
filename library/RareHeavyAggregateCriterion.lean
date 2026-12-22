module

public import RareTriangularLocal
public import RareHeavyActualDeletion

@[expose] public section

open Filter Set
open scoped Topology BigOperators
namespace RareHeavyActualDeletion

/-- The scheduling-to-block join. This is a reduction: the moving-depth limits alone
do not control fixed early terms, so the latter are explicitly required here. -/
theorem block_of_scheduled_increments
    (U : ℝ → ℕ → ℂ) (B : ℝ → ℕ) (k : ℝ) (C : ℂ)
    (hzero : ∀ a, U a 0=0)
    (hB : Tendsto B (𝓝[>] (0:ℝ)) atTop)
    (hschedule : ∀ N : ℝ → ℕ, Tendsto N (𝓝[>] (0:ℝ)) atTop →
      (∀ᶠ a in 𝓝[>] (0:ℝ), N a≤B a) →
      Tendsto (fun a => a^(-k) • (U a (N a+1)-U a (N a))) (𝓝[>] (0:ℝ)) (𝓝 C))
    (hfixed : ∀ j, ∃ M : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ),
      ‖a^(-k) • (U a (j+1)-U a j)-C‖ ≤ M) :
    Tendsto (fun a => (a^(-k) • U a (B a))/(B a:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 C) := by
  let F (a : ℝ) (j : ℕ) := a^(-k) • (U a (j+1)-U a j)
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

end RareHeavyActualDeletion
