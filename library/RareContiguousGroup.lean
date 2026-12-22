module

public import RareActualStationaryGroup

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace RareContiguousGroup

def group (n B i : ℕ) := min i n / B

def cuts (n B : ℕ) : Finset ℕ :=
  (Finset.range (n/B+1)).image fun j => j*B

theorem cut_count (n B : ℕ) : (cuts n B).card ≤ n/B+1 :=
  Finset.card_image_le.trans_eq (Finset.card_range _)

theorem cut_covers (n B : ℕ) (hB : 0 < B) (i : ℕ)
    (h : group n B i ≠ group n B (i+1)) : i+1 ∈ cuts n B := by
  have hin : i < n := by
    by_contra! hn
    apply h
    simp [group,min_eq_right hn,min_eq_right (show n ≤ i+1 by omega)]
  have hi1 : i+1 ≤ n := by omega
  have hg : i/B ≠ (i+1)/B := by
    simpa [group,min_eq_left hin.le,min_eq_left hi1] using h
  let k := (i+1)/B
  have hkdef := Nat.div_add_mod (i+1) B
  change B*k+(i+1)%B = i+1 at hkdef
  have hmod : (i+1)%B = 0 := by
    by_contra hmod
    have hlo : k*B ≤ i := by rw [Nat.mul_comm k B]; omega
    have hup : i < (k+1)*B := by
      rw [Nat.add_mul, one_mul, Nat.mul_comm k B]
      have hlt := Nat.mod_lt (i+1) hB
      omega
    exact hg (Nat.div_eq_of_lt_le hlo hup)
  have he : k*B = i+1 := by rwa [Nat.mul_comm,← Nat.add_zero (B*k),← hmod]
  have hk : k ≤ n/B := Nat.div_le_div_right hi1
  exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),he⟩

open RareRawRN RareRawPathLaw

/-- The observations in the actual contiguous padded grouped comparison.
In particular the combinatorial boundary count is proportional to n/B,
not the number of sites. -/
theorem actual_contiguous_group {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a q : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (mcoin : ∀ k, Measurable (coin k))
    (hi : iIndepFun coin ρ)
    (hm : ∀ k b, ρ (coin k ⁻¹' {b}) = transition a q k.2.1 b)
    (D n B : ℕ) (hD : 0 < D) (hB : 0 < B) (S : Set (Word Y n)) (mS : MeasurableSet S) :
    |(observedWord (transition a q) μ ν (stationary a q) n).real S -
      ((ρ.prod (nullWord (μ.prod ν) n)).map (groupedRaw D hD coin (group n B) n)).real S|
      ≤ a/(1-q+a) + (n:ℝ)*a*q^D + ((n/B+1:ℕ):ℝ)*(D:ℝ)^2*a^2 := by
  refine (actual_stationary_to_group ρ μ ν ha ha1 hq hq1 coin mcoin hi hm D n hD
    (group n B) (cuts n B) (cut_covers n B hB) S mS).trans ?_
  have hc : ((cuts n B).card : ℝ) ≤ ((n/B+1:ℕ):ℝ) := by exact_mod_cast cut_count n B
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (sq_nonneg _)) _

end RareContiguousGroup
