module

public import RareOmittedEventLimit
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

namespace RareCanonicalGrouped
open RareRawRN RareRawPathLaw RareContiguousGroup RareBlockBudgets

abbrev Key := ℕ × (Bool × ℕ)
abbrev Coins := Key → Bool

def coinLaw (a q : ℝ) (k : Key) : Measure Bool :=
  transition a q k.2.1 false • Measure.dirac false +
    transition a q k.2.1 true • Measure.dirac true

def coinProduct (a q : ℝ) : Measure Coins := Measure.infinitePi (coinLaw a q)

theorem coinLaw_singleton (a q : ℝ) (k : Key) (b : Bool) :
    coinLaw a q k {b} = transition a q k.2.1 b := by
  cases b <;> simp [coinLaw, Measure.dirac_apply']

theorem coinLaw_probability {a q : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (k : Key) : IsProbabilityMeasure (coinLaw a q k) := by
  constructor
  simp only [coinLaw, add_apply, smul_apply, Measure.dirac_apply',
    MeasurableSet.univ, indicator_of_mem, Set.mem_univ, Pi.one_apply, smul_eq_mul,mul_one]
  cases h : k.2.1
  · simp only [transition]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ha1) ha,sub_add_cancel,ENNReal.ofReal_one]
  · simp only [transition]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq,sub_add_cancel,ENNReal.ofReal_one]

def evalCoin (k : Key) (ω : Coins) : Bool := ω k

variable {Y : Type*} [MeasurableSpace Y]

def grouped (μ ν : Measure Y) (a q : ℝ) (n B D : ℕ) (hD : 0<D) (I : Finset ℕ) :
    Measure (Word Y n) :=
  ((coinProduct a q).prod (nullWord (μ.prod ν) n)).map
    (groupedRaw D hD (suppressStart I evalCoin) (group n B) n)

/-- Exact raw-event omitting errors for canonical independent Bernoulli
innovations. Their existence and correct law are not hypotheses. -/
theorem canonical_group_bound (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a q : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (n B D : ℕ) (hB : 0<B) (hD : 0<D) (I : Finset ℕ)
    (S : Set (Word Y n)) (mS : MeasurableSet S) :
    |(observedWord (transition a q) μ ν (stationary a q) n).real S -
      (grouped μ ν a q n B D hD I).real S| ≤
      a/(1-q+a) + (n:ℝ)*a*q^D + ((n/B+1:ℕ):ℝ)*(D:ℝ)^2*a^2 + (I.card:ℝ)*a := by
  let _ : ∀ k : Key, IsProbabilityMeasure (coinLaw a q k) :=
    coinLaw_probability ha ha1 hq hq1.le
  let _ : IsProbabilityMeasure (coinProduct a q) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (coinLaw a q)))
  have hi : iIndepFun evalCoin (coinProduct a q) :=
    iIndepFun_infinitePi (X := fun _ : Key => (id : Bool → Bool)) (fun _ => measurable_id)
  have hm (k : Key) (b : Bool) :
      coinProduct a q (evalCoin k ⁻¹' {b}) = transition a q k.2.1 b := by
    have hM : Measure.map (evalCoin k) (coinProduct a q) = coinLaw a q k :=
      Measure.infinitePi_map_eval _ _
    rw [← Measure.map_apply (show Measurable (evalCoin k) from measurable_pi_apply k) (measurableSet_singleton b), hM]
    exact coinLaw_singleton a q k b
  refine (stationary_to_suppressed_grouped (coinProduct a q) μ ν ha ha1 hq hq1
    evalCoin (fun k => measurable_pi_apply k) hi hm D n hD (group n B) (cuts n B) I
    (cut_covers n B hB) S mS).trans ?_
  have hc : ((cuts n B).card : ℝ) ≤ ((n/B+1:ℕ):ℝ) := by exact_mod_cast cut_count n B
  exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (sq_nonneg _)) _) _

/-- Probability of every event in the actual raw observation space differs by
at most epsilon eventually, uniformly on the compact entry-rate parameter
set and for terminal omitted sets of at most one block. -/
theorem canonical_group_exposure (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q H : ℝ} (hq : 0<q) (hq1 : q<1) (hH : 0≤H)
    (n : ℝ → ℕ) (h ρ : ℝ → ℝ) {τ : ℝ}
    (hT : Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (hρ : ∀ᶠ a in 𝓝[>] (0:ℝ), a^2≤ρ a)
    (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a∈Icc 0 H) :
    ∀ δ>0, ∀ᶠ a in 𝓝[>] (0:ℝ),
      ∃ hD : 0 < strip (2/(-Real.log q)) a,
        ∀ I : Finset ℕ, I.card ≤ block a → ∀ S : Set (Word Y (n a)), MeasurableSet S →
          |(observedWord (transition (h a*a) q) μ ν (stationary (h a*a) q) (n a)).real S -
            (grouped μ ν (h a*a) q (n a) (block a) (strip (2/(-Real.log q)) a) hD I).real S| < δ := by
  intro δ hδ
  let c := 2/(-Real.log q)
  have hc : 0<c := div_pos (by norm_num) (neg_pos.mpr (Real.log_neg hq hq1))
  have hsmall : 0 < (H+1)⁻¹ := inv_pos.mpr (by linarith)
  have hlim := (tendsto_order.1 (RareOmittedEventLimit.omitted_budget_tends hq hq1 hH
    n h ρ hT hρ hE)).2 δ hδ
  filter_upwards [hlim,hE,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
    (eventually_lt_nhds hsmall).filter_mono nhdsWithin_le_nhds,
    log_tends.eventually (eventually_ge_atTop 1)] with a hb ha hap haSmall hL
  have hapos : 0<a := hap
  have han : 0 ≤ h a*a := mul_nonneg ha.1 hapos.le
  have ha1 : h a*a ≤ 1 := by
    have hP : 0 < H+1 := by linarith
    have hle : a < 1/(H+1) := by simpa only [one_div] using haSmall
    have hh := (lt_div_iff₀ hP).mp hle
    calc
      _ ≤ (H+1)*a := mul_le_mul_of_nonneg_right (by linarith [ha.2]) hapos.le
      _ ≤ _ := by linarith
  have hD : 0<strip c a := Nat.ceil_pos.mpr (mul_pos hc (zero_lt_one.trans_le hL))
  have hB : 0<block a := Nat.ceil_pos.mpr (pow_pos (zero_lt_one.trans_le hL) _)
  refine ⟨hD,?_⟩
  intro I hI S mS
  refine (canonical_group_bound μ ν han ha1 hq.le hq1 (n a) (block a) (strip c a)
    hB hD I S mS).trans_lt ?_
  refine lt_of_le_of_lt ?_ hb
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI) han

end RareCanonicalGrouped
