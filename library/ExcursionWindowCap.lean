module

public import ExcursionOccupation
public import ExcursionSmooth

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace ExcursionWindowCap

theorem nat_width (U : Measure ℝ) (C : ℝ≥0∞)
    (hc : ∀ a : ℝ, U (Icc a (a+1)) ≤ C) (n : ℕ) (a : ℝ) :
    U (Icc a (a+(n:ℝ))) ≤ (n+1 : ℝ≥0∞) * C := by
  induction n with
  | zero =>
    simpa using (measure_mono (μ := U) (show Icc a (a+0) ⊆ Icc a (a+1) from
      Icc_subset_Icc_right (by linarith))).trans (hc a)
  | succ n ih =>
    have hsub : Icc a (a + (↑(n+1):ℝ)) ⊆
        Icc a (a+(n:ℝ)) ∪ Icc (a+n) (a+n+1) := by
      intro x hx
      have hl := hx.1
      have hu := hx.2
      simp only [Nat.cast_add, Nat.cast_one] at hu
      by_cases h : x ≤ a+n
      · exact Or.inl ⟨hl,h⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    calc
      _ ≤ U (Icc a (a+(n:ℝ))) + U (Icc (a+n) (a+n+1)) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ (n+1 : ℝ≥0∞) * C + C := add_le_add ih (hc _)
      _ = _ := by simp only [Nat.cast_succ, add_mul, one_mul]

theorem bounded_width (U : Measure ℝ) (C : ℝ≥0)
    (hc : ∀ a : ℝ, U (Icc a (a+1)) ≤ (C:ℝ≥0∞)) (b : ℝ) :
    ∃ M : ℝ≥0, ∀ a : ℝ, U (Icc a (a+b)) ≤ (M:ℝ≥0∞) := by
  obtain ⟨n, hn⟩ := exists_nat_ge b
  refine ⟨((n : ℝ≥0)+1) * C, fun a => ?_⟩
  exact (measure_mono (Icc_subset_Icc_right (show a+b ≤ a+(n:ℝ) by linarith))).trans
    (by simpa only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one]
      using nat_width U C hc n a)

theorem iid_potential_unit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (θ m : ℝ) (ht : 0 < θ) (hm : 0 ≤ m) (hm1 : m < 1)
    (hint : ∀ i, Integrable (fun ω => Real.exp (-θ * X i ω)) μ)
    (hex : ∀ i, (∫ ω, Real.exp (-θ * X i ω) ∂μ) = m) (b : ℝ) :
    (Measure.sum (fun n => μ.map (ExcursionOccupation.pos X n))) (Icc b (b+1)) ≤
      ENNReal.ofReal (Real.exp θ / (1-m)) := by
  rw [Measure.sum_apply _ measurableSet_Icc]
  have hP (n : ℕ) : Measurable (ExcursionOccupation.pos X n) :=
    Finset.measurable_sum _ (fun i _ => hX i)
  simp_rw [Measure.map_apply (hP _) measurableSet_Icc]
  exact ExcursionOccupation.uniform_iid μ X hX hi b θ m ht hm hm1 hint hex

theorem smooth_control_from_unit (U : Measure ℝ) (φ : ℝ → ℝ) {R B : ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (hs : ∀ z ∉ Icc (-R) R, φ z = 0)
    (hb : ∀ z, |φ z| ≤ B) (C : ℝ≥0)
    (hc : ∀ a : ℝ, U (Icc a (a+1)) ≤ (C:ℝ≥0∞)) :
    (∀ x, Integrable (fun z => φ (x-z)) U) ∧
    ∃ M : ℝ≥0, (∀ x, |ExcursionSmooth.smooth U φ x| ≤ M * B) ∧
      LipschitzWith ((2 : ℝ≥0) * M * K) (ExcursionSmooth.smooth U φ) := by
  obtain ⟨M,hM⟩ := bounded_width U C hc (2*R)
  have hh (x : ℝ) : U (Icc (x-R) (x+R)) ≤ (M:ℝ≥0∞) := by
    convert hM (x-R) using 3; ring
  have H := ExcursionSmooth.smooth_control U φ hφ hs hb M
    (fun x => ((hh x).trans_lt ENNReal.coe_lt_top).ne)
    (fun x => by simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.coe_ne_top (hh x))
  exact ⟨H.1, M, H.2⟩

end ExcursionWindowCap
