module

public import RareBlockBudgets
public import RareContiguousGroup
public import RareActualSuppressedGroup

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace RareOmittedEventLimit
open RareBlockBudgets RareRawRN RareRawPathLaw RareContiguousGroup

/-- For the manuscript's B and D scales, the entire original-model omitted
event error tends to zero even along moving h in the compact parameter set.
The last term pays for discarding at most one terminal block of starts. -/
theorem omitted_budget_tends {q H : ℝ} (hq : 0 < q) (hq1 : q < 1) (hH : 0 ≤ H)
    (n : ℝ → ℕ) (h ρ : ℝ → ℝ) {τ : ℝ}
    (hT : Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (hρ : ∀ᶠ a in 𝓝[>] (0:ℝ), a^2 ≤ ρ a)
    (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a ∈ Icc 0 H) :
    let c := 2/(-Real.log q)
    let A := fun a => h a*a
    Tendsto (fun a => A a/(1-q+A a) + (n a:ℝ)*A a*q^(strip c a) +
      ((n a / block a + 1 : ℕ):ℝ)*(strip c a:ℝ)^2*(A a)^2 +
      (block a:ℝ)*A a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let c := 2/(-Real.log q)
  let A : ℝ → ℝ := fun a => h a*a
  let l := 𝓝[>] (0:ℝ)
  have haLim : Tendsto A l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_id.mono_left nhdsWithin_le_nhds
      : Tendsto (fun a : ℝ => a) l (𝓝 0)).const_mul H)
    filter_upwards [hE,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a ha ha'
    have han : 0 ≤ a := (show 0 < a from ha').le
    rw [Real.norm_of_nonneg (mul_nonneg ha.1 han)]
    exact mul_le_mul_of_nonneg_right ha.2 han
  have ha0 : Tendsto (fun a => A a/(1-q+A a)) l (𝓝 0) := by
    have hd : Tendsto (fun a => 1-q+A a) l (𝓝 (1-q)) := by
      simpa only [add_zero] using (tendsto_const_nhds.add haLim :
        Tendsto (fun a => 1-q+A a) l (𝓝 (1-q+0)))
    change Tendsto (A / (fun a => 1-q+A a)) l (𝓝 0)
    simpa only [zero_div] using haLim.div hd (sub_pos.mpr hq1).ne'
  have s := actual_schedule hq hq1 hH (p := 2) (by norm_num) n h ρ hT hρ hE
  have hb : Tendsto (fun a => A a*(block a:ℝ)) l (𝓝 0) := s.1
  have hcap : Tendsto (fun a => (n a:ℝ)*A a*q^(strip c a)) l (𝓝 0) := by
    simpa only [A,mul_assoc] using s.2.1
  have hcross : Tendsto (fun a => ((n a/block a:ℕ):ℝ)*(strip c a:ℝ)^2*(A a)^2) l (𝓝 0) := s.2.2.1
  have hc : 0 ≤ c := div_nonneg (by norm_num) (neg_pos.mpr (Real.log_neg hq hq1)).le
  have hf : ∀ᶠ a in l, (strip c a:ℝ)^2/(block a:ℝ) < 1 :=
    (tendsto_order.1 (strip_fraction hc)).2 1 zero_lt_one
  have hextra : Tendsto (fun a => (strip c a:ℝ)^2*(A a)^2) l (𝓝 0) := by
    have hh : Tendsto (fun a => (A a*(block a:ℝ))^2) l (𝓝 0) := by
      simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0)] using hb.pow 2
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [hf,log_tends.eventually (eventually_ge_atTop 1)] with a ha hL
    have hB : 1 ≤ (block a:ℝ) := (one_le_pow₀ hL (n:=5)).trans (block_bounds hL).1
    have hD2 : (strip c a:ℝ)^2 ≤ (block a:ℝ) :=
      ((div_lt_iff₀ (zero_lt_one.trans_le hB)).mp ha).le.trans_eq (one_mul _)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    calc
      _ ≤ ((block a:ℝ)^2)*(A a)^2 :=
        mul_le_mul_of_nonneg_right (hD2.trans (by nlinarith)) (sq_nonneg _)
      _ = _ := by ring
  have hcross' : Tendsto (fun a => ((n a/block a+1:ℕ):ℝ)*(strip c a:ℝ)^2*(A a)^2) l (𝓝 0) := by
    have haux : Tendsto (fun a => ((n a/block a:ℕ):ℝ)*(strip c a:ℝ)^2*(A a)^2 +
        (strip c a:ℝ)^2*(A a)^2) l (𝓝 0) := by
      simpa only [add_zero] using hcross.add hextra
    refine haux.congr' ?_
    exact .of_forall fun a => by dsimp only; rw [Nat.cast_add,Nat.cast_one]; ring
  simpa only [mul_comm (block _ : ℝ),add_zero] using (((ha0.add hcap).add hcross').add hb)

end RareOmittedEventLimit
