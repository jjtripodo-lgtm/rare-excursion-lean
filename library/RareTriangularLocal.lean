module

public import RareTriangularAverage
public import RareScheduleJoint

@[expose] public section

open Filter Set
open scoped Topology
namespace RareTriangularAverage

theorem triangular_locally_bounded {X : Type*} (l : Filter X) (F : X → ℕ → ℂ)
    (N : X → ℕ) (C : ℂ)
    (hF : Tendsto (fun p : X×ℕ => F p.1 p.2)
      ((l ×ˢ atTop) ⊓ 𝓟 {p : X×ℕ | p.2 ≤ N p.1}) (𝓝 C))
    (hN : Tendsto N l atTop)
    (hlocal : ∀ j, ∃ M : ℝ, ∀ᶠ a in l, ‖F a j-C‖ ≤ M) :
    Tendsto (fun a => (∑ j ∈ Finset.range (N a), F a j)/(N a:ℂ)) l (𝓝 C) := by
  classical
  let E (a : X) (j : ℕ) := if j≤N a then F a j else C
  have hc : (fun p : X×ℕ => F p.1 p.2) =ᶠ[(l ×ˢ atTop) ⊓ 𝓟 {p : X×ℕ | p.2 ≤ N p.1}]
      (fun p => E p.1 p.2) := by
    apply Eventually.filter_mono inf_le_right
    exact eventually_principal.mpr (fun p hp => by simp [E,show p.2≤N p.1 from hp])
  obtain ⟨A,hA,B,hB,hAB⟩ := eventually_prod_iff.mp (eventually_inf_principal.mp
    ((Metric.tendsto_nhds.1 hF) 1 zero_lt_one))
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hB
  choose L hL using hlocal
  let M := 1+∑ j ∈ Finset.range J, max 0 (L j)
  have hLe : ∀ᶠ a in l, ∀ j ∈ Finset.range J, ‖F a j-C‖ ≤ L j :=
    (eventually_all_finset _).2 (fun j _ => hL j)
  have hME : ∀ᶠ a in l, ∀ j, ‖E a j-C‖ ≤ M := by
    filter_upwards [hA,hLe] with a ha he j
    have hMp : 1≤M := by
      have hnon : 0≤∑ j ∈ Finset.range J, max 0 (L j) :=
        Finset.sum_nonneg (fun _ _ => le_max_left ..)
      dsimp [M]
      linarith
    by_cases hj : j ≤ N a
    · rw [show E a j=F a j by simp [E,hj]]
      by_cases htail : J≤j
      · have hb := hAB ha (hJ j htail) hj
        change dist (F a j) C < 1 at hb
        rw [dist_eq_norm] at hb
        exact hb.le.trans hMp
      · have hjJ : j∈Finset.range J := Finset.mem_range.mpr (lt_of_not_ge htail)
        have hf : max 0 (L j) ≤ ∑ k ∈ Finset.range J, max 0 (L k) :=
          Finset.single_le_sum (fun k _ => le_max_left 0 (L k)) hjJ
        exact (he j hjJ).trans ((le_max_right 0 _).trans (hf.trans (by dsimp [M]; linarith)))
    · simpa [E,hj] using (zero_le_one.trans hMp)
  have ht := triangular l E N C M (hF.congr' hc) hN hME
  apply ht.congr'
  exact Eventually.of_forall (fun a => by
    apply congrArg (fun z : ℂ => z/(N a:ℂ))
    exact Finset.sum_congr rfl (fun j hj => by
      simp [E,(Finset.mem_range.mp hj).le]))
end RareTriangularAverage
