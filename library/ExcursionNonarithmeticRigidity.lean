module

public import ExcursionHarmonicConstant
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

open MeasureTheory Filter Set Topology
namespace ExcursionHarmonicEnergy

/-- The usual nonarithmetic law hypothesis forces the additive subgroup of
the support to be dense. -/
theorem support_dense_of_nonarithmetic (F : Measure ℝ)
    (hna : ∀ c : ℝ, 0 < c → ¬ (∀ᵐ x ∂F, x ∈ AddSubgroup.zmultiples c)) :
    Dense ((AddSubgroup.closure F.support : AddSubgroup ℝ) : Set ℝ) := by
  let G := AddSubgroup.closure F.support
  rcases G.dense_or_isCyclic with hd | hc
  · exact hd
  · obtain ⟨c,hc⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq G).mp hc
    have ha : ∀ᵐ w ∂F, w ∈ AddSubgroup.zmultiples c := by
      filter_upwards [F.support_mem_ae] with x hx
      have hv : x ∈ G := AddSubgroup.subset_closure hx
      rw [← hc] at hv
      exact hv
    rcases lt_trichotomy c 0 with hn | hz | hp
    · exfalso
      apply hna (-c) (neg_pos.mpr hn)
      filter_upwards [ha] with w hw
      change ∃ z : ℤ, z • c = w at hw
      rcases hw with ⟨z,hz⟩
      change ∃ k : ℤ, k • (-c) = w
      exact ⟨-z, by rw [neg_zsmul, zsmul_neg, neg_neg, hz]⟩
    · subst c
      exfalso
      apply hna 1 zero_lt_one
      filter_upwards [ha] with w hw
      rw [AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot] at hw
      rw [hw]
      exact AddSubgroup.zero_mem _
    · exact (hna c hp ha).elim

theorem nonarithmetic_bounded_harmonic_constant (F : Measure ℝ) [IsProbabilityMeasure F]
    (hna : ∀ c : ℝ, 0 < c → ¬ (∀ᵐ x ∂F, x ∈ AddSubgroup.zmultiples c))
    (h : ℝ → ℝ) (hc : Continuous h) (C : ℝ) (hC : ∀ x, |h x| ≤ C)
    (harm : ∀ x, (∫ y, h (x+y) ∂F) = h x) :
    ∀ a b, h a = h b := by
  apply harmonic_constant F h hc C hC harm F.support (support_dense_of_nonarithmetic F hna)
  intro w hw U hU
  exact ((Measure.mem_support_iff_forall w).mp hw U hU).ne'

end ExcursionHarmonicEnergy
