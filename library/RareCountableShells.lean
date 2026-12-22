module

public import RareDyadicShellMeasure
public import RareDyadicShellSequence
public import RareJumpMoment
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RareCutoffCompound
noncomputable section

theorem shellSeq_sum_measure (κ R : ℝ) :
    Measure.sum (shellSeq κ R) = RarePoissonIntensity.intensity κ R := by
  let ν := RarePoissonIntensity.intensity κ R
  have ha : ∀ᵐ x ∂ν, x ∈ Ioi (0:ℝ) := by
    rw [ae_iff]
    have he : {x : ℝ | x ∉ Ioi (0:ℝ)} = Iic 0 := by ext x; simp
    rw [he]
    exact RarePoissonIntensity.intensity_no_nonpositive κ R
  have hself : ν.restrict (Ioi (0:ℝ)) = ν := Measure.restrict_eq_self_of_ae_mem ha
  ext s hs
  rw [Measure.sum_apply _ hs]
  let u := fun n => s ∩ Ioi (delta n)
  have hmono : Monotone u := by
    intro a b hab x hx
    exact ⟨hx.1,(Ioi_subset_Ioi (by
      unfold delta
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab))) hx.2⟩
  have hUnion : (⋃ n, u n) = s ∩ Ioi (0:ℝ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact ⟨hn.1,(delta_pos n).trans hn.2⟩
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < x from hx.2)
      exact mem_iUnion.mpr ⟨n,hx.1,hn⟩
  have ht := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hUnion,← Measure.restrict_apply hs,hself] at ht
  have heval (k : ℕ) : ((∑ i ∈ Finset.range k, shellSeq κ R i) : Measure ℝ) s =
      ∑ i ∈ Finset.range k, (shellSeq κ R i) s := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,add_apply,ih]
  have hEq (n : ℕ) : (∑ i ∈ Finset.range (n+1), (shellSeq κ R i) s) = ν (u n) := by
    rw [← heval, shellSeq_sum, levyCut, Measure.restrict_apply hs]
  have ht' := CompleteLattice.summable.hasSum.tendsto_sum_nat
      (f := fun i => shellSeq κ R i s)
  have ht'' := ht'.comp (tendsto_add_atTop_nat 1)
  have he := tendsto_nhds_unique (show Tendsto (fun n => ∑ i ∈ Finset.range (n+1), shellSeq κ R i s)
      atTop (𝓝 (∑' i, shellSeq κ R i s)) from ht'')
    (ht.congr (fun n => (hEq n).symm))
  exact he

theorem shell_log_sq_sums {κ R h : ℝ} (hκ : 1 < κ) (hκ2 : κ < 2) (hR : 0 ≤ R) (hh : 0 ≤ h) :
    HasSum (fun n : ℕ => ∫ x, Real.log (1+h*x)^2 ∂shellSeq κ R n)
      (∫ x, Real.log (1+h*x)^2 ∂RarePoissonIntensity.intensity κ R) := by
  rw [← shellSeq_sum_measure κ R]
  exact hasSum_integral_measure ((shellSeq_sum_measure κ R).symm ▸ RareJumpMoment.log_sq_integrable hκ hκ2 hR hh)

end
end RareCutoffCompound
