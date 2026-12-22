module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IsLUB

@[expose] public section

open Filter Set Topology

namespace RareSchedule
theorem joint_of_schedules {E : Type*} [TopologicalSpace E] (f : ℝ × ℕ → E) (c : E)
    (B : ℝ → ℕ) (hB : Tendsto B (𝓝[>] (0:ℝ)) atTop)
    (hF : ∀ N : ℝ → ℕ, Tendsto N (𝓝[>] (0:ℝ)) atTop →
      (∀ᶠ a in 𝓝[>] (0:ℝ), N a ≤ B a) →
      Tendsto (fun a => f (a,N a)) (𝓝[>] (0:ℝ)) (𝓝 c)) :
    Tendsto f (((𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℕ)) ⊓ 𝓟 {x | x.2 ≤ B x.1}) (𝓝 c) := by
  classical
  rw [tendsto_def]
  intro U hU
  let basis := (((nhdsGT_basis (0:ℝ)).prod (atTop_basis (α:=ℕ))).inf_principal
    {x : ℝ × ℕ | x.2 ≤ B x.1})
  by_contra h
  have bad (δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
      ∃ a j, (0 < a ∧ a < δ) ∧ m ≤ j ∧ j ≤ B a ∧ f (a,j) ∉ U := by
    by_contra! hh
    apply h
    apply basis.mem_iff.mpr
    refine ⟨(δ,m),⟨hδ,trivial⟩,?_⟩
    rintro ⟨a,j⟩ ⟨⟨ha,hj⟩,hjB⟩
    exact hh a j ha hj hjB
  obtain ⟨δ,_,hδ,hdl⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ) < 1 by norm_num)
  choose a j hj using fun m : ℕ => bad (δ m) (hδ m).1 m
  let N (x : ℝ) := if hx : ∃ m, a m = x then j (Nat.find hx) else B x
  have hnle (x : ℝ) : N x ≤ B x := by
    unfold N
    split
    next hh =>
      have he := Nat.find_spec hh
      exact (hj (Nat.find hh)).2.2.1.trans_eq (congrArg B he)
    next => exact le_rfl
  have hnlim : Tendsto N (𝓝[>] (0:ℝ)) atTop := by
    apply tendsto_atTop.mpr
    intro m
    have hav : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ k ∈ Finset.range m, x < a k :=
      (Finset.eventually_all _).mpr fun k _ =>
        (eventually_lt_nhds (hj k).1.1).filter_mono nhdsWithin_le_nhds
    filter_upwards [hav,tendsto_atTop.mp hB m] with x hx hxB
    unfold N
    split
    next he =>
      have hh := Nat.find_spec he
      have hm : m ≤ Nat.find he := by
        by_contra! hn
        exact (not_lt_of_ge hh.le) (hx (Nat.find he) (Finset.mem_range.mpr hn))
      exact hm.trans (hj (Nat.find he)).2.1
    next => exact hxB
  have hal : Tendsto a atTop (𝓝[>] (0:ℝ)) := by
    apply (nhdsGT_basis (0:ℝ)).tendsto_right_iff.mpr
    intro ε hε
    filter_upwards [hdl.eventually (eventually_lt_nhds hε)] with m hm
    exact ⟨(hj m).1.1,(hj m).1.2.trans hm⟩
  have badAlong (m : ℕ) : f (a m,N (a m)) ∉ U := by
    have he : ∃ k, a k = a m := ⟨m,rfl⟩
    simp only [N,dite_eq_left he]
    obtain hspec := Nat.find_spec he
    intro hm
    exact (hj (Nat.find he)).2.2.2 (show f (a (Nat.find he),j (Nat.find he)) ∈ U by
      have eq : f (a (Nat.find he),j (Nat.find he)) = f (a m,j (Nat.find he)) :=
        congrArg f (Prod.ext hspec rfl)
      rwa [eq])
  have goodAlong := ((hF N hnlim (Eventually.of_forall hnle)).comp hal).eventually (show ∀ᶠ x in 𝓝 c, x∈U from hU)
  have empty : ∀ᶠ _m in (atTop : Filter ℕ), False := by
    filter_upwards [goodAlong] with m hm
    exact badAlong m hm
  obtain ⟨k,hk⟩ := eventually_atTop.mp empty
  exact hk k le_rfl
end RareSchedule
