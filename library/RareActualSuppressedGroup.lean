module

public import RareActualStationaryGroup

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace RareRawPathLaw
open RareRawRN RareAttemptBudget
variable {Ω Y G : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

def suppressStart (I : Finset ℕ) (coin : ℕ × (Bool × ℕ) → Ω → Bool)
    (k : ℕ × (Bool × ℕ)) (ω : Ω) :=
  if k.1∈I ∧ k.2=(false,0) then false else coin k ω

omit [MeasurableSpace Ω] in
theorem suppressStart_visitLen (I : Finset ℕ) (D : ℕ) (hD : 0<D)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (ω : Ω) (k : ℕ) :
    visitLen D hD (suppressStart I coin) ω k = visitLen D hD coin ω k := by
  unfold visitLen
  apply Nat.find_congr'
  intro j
  simp [suppressStart]

/-- Exact omitted-start cost on the actual grouped renderer: suppress only
attempts on the designated terminal residual/strip sites. Length marks and
emission tapes are untouched. No latent label is added to the observation. -/
theorem suppress_grouped_starts (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a : ℝ} (ha : 0 ≤ a)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (mcoin : ∀ k, Measurable (coin k))
    (hm : ∀ k, ρ (coin (k,(false,0)) ⁻¹' {true}) = ENNReal.ofReal a)
    (D n : ℕ) (hD : 0<D) (grp : ℕ → G) (I : Finset ℕ)
    (S : Set (Word Y n)) (mS : MeasurableSet S) :
    |((ρ.prod (nullWord (μ.prod ν) n)).map (groupedRaw D hD coin grp n)).real S -
      ((ρ.prod (nullWord (μ.prod ν) n)).map (groupedRaw D hD (suppressStart I coin) grp n)).real S|
      ≤ (I.card:ℝ)*a := by
  let W := nullWord (μ.prod ν) n
  let _ : IsProbabilityMeasure W := null_probability (μ.prod ν) n
  let st (i : ℕ) := coin (i,(false,0))
  let bad : Set Ω := {ω | ∃ i∈I, st i ω=true}
  have hB := suppress_attempts_budget ρ st (ENNReal.ofReal a) hm I
  have mX := groupedRaw_measurable (Y:=Y) D hD coin mcoin grp n
  have mc (k : ℕ × (Bool × ℕ)) : Measurable (suppressStart I coin k) := by
    unfold suppressStart
    split
    · exact measurable_const
    · exact mcoin k
  have mY := groupedRaw_measurable (Y:=Y) D hD (suppressStart I coin) mc grp n
  have H := observed_event_coupling (ρ.prod W) (groupedRaw D hD coin grp n)
    (groupedRaw D hD (suppressStart I coin) grp n) mX mY (Prod.fst ⁻¹' bad) ?_ S mS
  · have hproj : (ρ.prod W).real (Prod.fst ⁻¹' bad) = (ρ bad).toReal := by
      rw [Measure.real, show Prod.fst ⁻¹' bad = bad ×ˢ (univ : Set (Word (Y×Y) n)) by ext; simp,
        Measure.prod_prod, measure_univ, mul_one]
    rw [hproj] at H
    have hb' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hB
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal ha] using H.trans hb'
  · intro z hz
    have hs (i : ℕ) : suppressStart I coin (i,(false,0)) z.1 = coin (i,(false,0)) z.1 := by
      by_cases hi : i∈I
      · have hf : st i z.1=false := Bool.eq_false_iff.mpr (fun h => hz ⟨i,hi,h⟩)
        simpa [suppressStart,hi,st] using hf.symm
      · simp [suppressStart,hi]
    unfold groupedRaw
    simp only [suppressStart_visitLen, hs]

theorem stationary_to_suppressed_grouped (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a q : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (mcoin : ∀ k, Measurable (coin k))
    (hi : iIndepFun coin ρ)
    (hm : ∀ k b, ρ (coin k ⁻¹' {b}) = transition a q k.2.1 b)
    (D n : ℕ) (hD : 0 < D) (grp : ℕ → G) (cuts I : Finset ℕ)
    (hcut : ∀ i, grp i ≠ grp (i+1) → i+1∈cuts) (S : Set (Word Y n)) (mS : MeasurableSet S) :
    |(observedWord (transition a q) μ ν (stationary a q) n).real S -
      ((ρ.prod (nullWord (μ.prod ν) n)).map
        (groupedRaw D hD (suppressStart I coin) grp n)).real S|
      ≤ a/(1-q+a) + (n:ℝ)*a*q^D + (cuts.card:ℝ)*(D:ℝ)^2*a^2 + (I.card:ℝ)*a := by
  have H1 := actual_stationary_to_group ρ μ ν ha ha1 hq hq1 coin mcoin hi hm D n hD grp cuts hcut S mS
  have H2 := suppress_grouped_starts ρ μ ν ha coin mcoin (fun k => hm (k,(false,0)) true)
    D n hD grp I S mS
  let P := (observedWord (transition a q) μ ν (stationary a q) n).real S
  let Q := ((ρ.prod (nullWord (μ.prod ν) n)).map (groupedRaw D hD coin grp n)).real S
  let U := ((ρ.prod (nullWord (μ.prod ν) n)).map (groupedRaw D hD (suppressStart I coin) grp n)).real S
  change |P-U| ≤ _
  rw [show P-U = (P-Q)+(Q-U) by ring]
  exact (abs_add_le _ _).trans (add_le_add H1 H2)

end RareRawPathLaw
