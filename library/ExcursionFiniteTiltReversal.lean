module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
open scoped BigOperators

namespace ExcursionFiniteTiltReversal

def reindex {I A : Type*} (e : Equiv.Perm I) : Equiv.Perm (I → A) where
  toFun ω i := ω (e i)
  invFun ω i := ω (e.symm i)
  left_inv ω := by ext i; simp
  right_inv ω := by ext i; simp

theorem prod_tilt_reindex {I A : Type*} [Fintype I]
    (e : Equiv.Perm I) (w : A → ℝ) (ω : I → A) :
    (∏ i, w (reindex e ω i)) = ∏ i, w (ω i) := by
  exact Fintype.prod_equiv e (fun i => w (reindex e ω i)) (fun i => w (ω i))
    (fun _ => rfl)

theorem expectation_tilt_reindex {I A : Type*}
    [Fintype I] [DecidableEq I] [Fintype A]
    (e : Equiv.Perm I) (w : A → ℝ) (g : (I → A) → ℝ) :
    (∑ ω : I → A, (∏ i, w (ω i)) * g (reindex e ω)) =
      ∑ ω : I → A, (∏ i, w (ω i)) * g ω := by
  apply Fintype.sum_equiv (reindex e)
  intro ω
  rw [prod_tilt_reindex]

/-- Exact finite-support reversal under product tilt; normalization and
identification of a particular prefix/suffix payoff are separate. -/
theorem iid_kappa_weighted_path_reversal {n : ℕ} {A : Type*} [Fintype A]
    (p a : A → ℝ) (k : ℝ) (g : (Fin n → A) → ℝ) :
    (∑ ω : Fin n → A,
      (∏ i, p (ω i) * (a (ω i))^k) * g (fun i => ω i.rev)) =
    ∑ ω : Fin n → A, (∏ i, p (ω i) * (a (ω i))^k) * g ω := by
  exact expectation_tilt_reindex Fin.revPerm (fun z => p z * (a z)^k) g

end ExcursionFiniteTiltReversal
