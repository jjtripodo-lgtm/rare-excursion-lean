module

public import RareRandomizedRiskTransfer
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory Topology
namespace RareExtremeRisk
open RareRandomizedRiskTransfer

theorem value_in_unit {X Θ : Type*} [MeasurableSpace X] [Nonempty Θ]
    (Q : Measure X) (P : Θ → Measure X)
    [IsProbabilityMeasure Q] [∀ t, IsProbabilityMeasure (P t)] :
    value Q P ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact le_csInf (value_set_nonempty Q P) (by rintro _ ⟨f,hf,rfl⟩; exact worst_nonnegative Q P (f := f) hf)
  · have h0 : Test (fun _ : X => (0:ℝ)) := ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
    refine (csInf_le (value_set_bddBelow Q P)
      (show worst Q P (fun _ => 0) ∈ _ from ⟨_,h0,rfl⟩)).trans ?_
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨t,rfl⟩
    simp [risk]

theorem value_decreases_under_prefix {X Y Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty Θ] (Q : Measure X) (P : Θ → Measure X)
    [IsProbabilityMeasure Q] [∀ t, IsProbabilityMeasure (P t)]
    (Q' : Measure Y) (P' : Θ → Measure Y)
    [IsProbabilityMeasure Q'] [∀ t, IsProbabilityMeasure (P' t)]
    (trunc : X → Y) (hp : Measurable trunc)
    (hQ : Q.map trunc = Q') (hP : ∀ t, (P t).map trunc = P' t) :
    value Q P ≤ value Q' P' := by
  have h := value_le_of_kernel (Kernel.deterministic trunc hp) Q P Q' P'
    (ε := 0) (δ := 0)
    (fun s _ => by rw [Measure.deterministic_comp_eq_map hp,hQ,sub_self,abs_zero])
    (fun t s _ => by rw [Measure.deterministic_comp_eq_map hp,hP t,sub_self,abs_zero])
  simpa using h

variable {ι : Type*} {l : Filter ι}

theorem zero_exposure (ρ : ι → ℝ) (n : ι → ℕ) (R : ι → ℕ → ℝ)
    (r : ℝ → ℝ) (hρ : ∀ᶠ a in l, 0 < ρ a)
    (hmono : ∀ a, Antitone (R a)) (h1 : ∀ a m, R a m ≤ 1)
    (hn : Tendsto (fun a => (n a:ℝ)*ρ a) l (𝓝 0))
    (hfixed : ∀ T > 0, Tendsto (fun a => R a ⌊T/(ρ a)⌋₊) l (𝓝 (r T)))
    (hzero : Tendsto r (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (fun a => R a (n a)) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hT : ∀ᶠ T in 𝓝[>] (0:ℝ), 1-ε < r T :=
    hzero.eventually (eventually_gt_nhds (by linarith))
  have hp : ∀ᶠ T in 𝓝[>] (0:ℝ), 0 < T := self_mem_nhdsWithin
  obtain ⟨T,hT,hp⟩ := (hT.and hp).exists
  have ha := (hfixed T hp).eventually (eventually_gt_nhds hT)
  have hb := hn.eventually (eventually_lt_nhds hp)
  filter_upwards [ha,hb,hρ] with a hA hB hρa
  have hna : n a ≤ ⌊T/ρ a⌋₊ := Nat.le_floor ((le_div_iff₀ hρa).2 hB.le)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (h1 a (n a))),neg_sub]
  exact (sub_lt_comm).2 (hA.trans_le (hmono a hna))

theorem infinite_exposure (ρ : ι → ℝ) (n : ι → ℕ) (R : ι → ℕ → ℝ)
    (r : ℝ → ℝ) (hρ : ∀ᶠ a in l, 0 < ρ a)
    (hmono : ∀ a, Antitone (R a)) (h0 : ∀ a m, 0 ≤ R a m)
    (hn : Tendsto (fun a => (n a:ℝ)*ρ a) l atTop)
    (hfixed : ∀ T > 0, Tendsto (fun a => R a ⌊T/(ρ a)⌋₊) l (𝓝 (r T)))
    (hinf : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun a => R a (n a)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hT := hinf.eventually (eventually_lt_nhds he)
  obtain ⟨T,hT,hp⟩ := (hT.and (eventually_ge_atTop (1:ℝ))).exists
  have hp' : 0 < T := by linarith
  have ha := (hfixed T hp').eventually (eventually_lt_nhds hT)
  have hb := hn.eventually (eventually_ge_atTop T)
  filter_upwards [ha,hb,hρ] with a hA hB hρa
  have hna : ⌊T/ρ a⌋₊ ≤ n a := by
    exact_mod_cast (Nat.floor_le (div_nonneg hp'.le hρa.le)).trans
      ((div_le_iff₀ hρa).2 hB)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (h0 a (n a))]
  exact (hmono a hna).trans_lt hA

end RareExtremeRisk
