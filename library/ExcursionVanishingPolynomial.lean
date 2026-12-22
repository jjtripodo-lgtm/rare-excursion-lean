module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Topology.Algebra.Monoid.Defs

@[expose] public section

open Filter Set
open scoped Topology
namespace ExcursionVanishingPolynomial

theorem head_vanish (m : ℕ) (a : ℕ → ℝ) {k : ℝ} (hk : (m:ℝ) < k) (C : ℝ)
    (h : ∀ᶠ y : ℝ in 𝓝[>] 0, |∑ j ∈ Finset.range (m+1), a j*y^j| ≤ C*y^k) :
    a 0 = 0 := by
  have hk0 : 0 < k := (Nat.cast_nonneg m).trans_lt hk
  have hT : Tendsto (fun y : ℝ => C*y^k) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 k (Or.inr hk0.le)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    simpa [Real.zero_rpow hk0.ne'] using h.const_mul C
  have hzero : Tendsto (fun y => ∑ j ∈ Finset.range (m+1), a j*y^j) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using h) hT
  have hc : Continuous (fun y : ℝ => ∑ j ∈ Finset.range (m+1), a j*y^j) :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_pow j))
  have he : ((fun y : ℝ => ∑ j ∈ Finset.range (m+1), a j*y^j) 0) = a 0 := by
    dsimp only
    rw [Finset.sum_range_succ']
    simp
  simpa only [he] using tendsto_nhds_unique
    (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)) hzero

theorem vanish (m : ℕ) (a : ℕ → ℝ) {k : ℝ} (hk : (m:ℝ) < k) (C : ℝ)
    (h : ∀ᶠ y : ℝ in 𝓝[>] 0, |∑ j ∈ Finset.range (m+1), a j*y^j| ≤ C*y^k) :
    ∀ j ≤ m, a j = 0 := by
  induction m generalizing a k with
  | zero =>
    intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    simpa [this] using head_vanish 0 a hk C h
  | succ m ih =>
    have h0 := head_vanish (m+1) a hk C h
    have hk' : (m:ℝ) < k-1 := by
      rw [Nat.cast_succ] at hk
      linarith
    have hbound : ∀ᶠ y : ℝ in 𝓝[>] 0, |∑ j ∈ Finset.range (m+1), a (j+1)*y^j| ≤ C*y^(k-1) := by
      filter_upwards [h,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with y hy hpos
      have hj : 0 < y := hpos
      rw [Finset.sum_range_succ',h0,zero_mul,add_zero] at hy
      have e : (∑ x ∈ Finset.range (m+1), a (x+1)*y^(x+1)) =
          (∑ j ∈ Finset.range (m+1), a (j+1)*y^j) * y := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ,mul_assoc]
      rw [e, abs_mul,abs_of_pos hj] at hy
      rw [Real.rpow_sub hj,Real.rpow_one,← mul_div_assoc]
      exact (le_div_iff₀ hj).mpr hy
    have hz := ih (fun j => a (j+1)) hk' hbound
    intro j hj
    cases j with
    | zero => exact h0
    | succ j => exact hz j (Nat.succ_le_succ_iff.mp hj)

end ExcursionVanishingPolynomial
