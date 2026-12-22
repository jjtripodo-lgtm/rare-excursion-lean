module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Filter Set
open scoped Topology
namespace RareTriangularAverage

/-- Upgrade the sequential criterion for varying parameters and diverging
depths to the actual joint parameter-depth limit. -/
theorem joint_of_sequences {X : Type*} (l : Filter X) [l.IsCountablyGenerated]
    (F : X → ℕ → ℂ) (C : ℂ)
    (h : ∀ (x : ℕ → X) (j : ℕ → ℕ), Tendsto x atTop l → Tendsto j atTop atTop →
      Tendsto (fun n => F (x n) (j n)) atTop (𝓝 C)) :
    Tendsto (fun p : X×ℕ => F p.1 p.2) (l ×ˢ atTop) (𝓝 C) := by
  apply tendsto_iff_seq_tendsto.2
  intro p hp
  exact h (fun n => (p n).1) (fun n => (p n).2)
    (tendsto_fst.comp hp) (tendsto_snd.comp hp)

/-- Sequential criterion on the actual triangular range. -/
theorem joint_below_of_sequences {X : Type*} (l : Filter X) [l.IsCountablyGenerated]
    (F : X → ℕ → ℂ) (N : X → ℕ) (C : ℂ)
    (h : ∀ (x : ℕ → X) (j : ℕ → ℕ), Tendsto x atTop l → Tendsto j atTop atTop →
      (∀ᶠ m in atTop, j m ≤ N (x m)) →
      Tendsto (fun n => F (x n) (j n)) atTop (𝓝 C)) :
    Tendsto (fun p : X×ℕ => F p.1 p.2)
      ((l ×ˢ atTop) ⊓ 𝓟 {p : X×ℕ | p.2 ≤ N p.1}) (𝓝 C) := by
  apply tendsto_iff_seq_tendsto.2
  intro p hp
  obtain ⟨hp₁,hp₂⟩ := tendsto_inf.1 hp
  exact h (fun n => (p n).1) (fun n => (p n).2)
    (tendsto_fst.comp hp₁) (tendsto_snd.comp hp₁)
    (tendsto_principal.1 hp₂)

/-- A joint parameter-depth limit gives the finite triangular average. Initial
depths are estimated by the explicit uniform bound, not thrown away. -/
theorem triangular {X : Type*} (l : Filter X) (F : X → ℕ → ℂ) (N : X → ℕ)
    (C : ℂ) (M : ℝ)
    (hF : Tendsto (fun p : X×ℕ => F p.1 p.2)
      ((l ×ˢ atTop) ⊓ 𝓟 {p : X×ℕ | p.2 ≤ N p.1}) (𝓝 C))
    (hN : Tendsto N l atTop)
    (hM : ∀ᶠ a in l, ∀ j, ‖F a j-C‖ ≤ M) :
    Tendsto (fun a => (∑ j ∈ Finset.range (N a), F a j)/(N a:ℂ)) l (𝓝 C) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have he : 0 < ε/3 := by linarith
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp (eventually_inf_principal.mp ((Metric.tendsto_nhds.1 hF) (ε/3) he))
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hQ
  have hInv : Tendsto (fun a => (N a:ℝ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hSmall : ∀ᶠ a in l, (J:ℝ)*M/(N a:ℝ) < ε/3 := by
    have hlim : Tendsto (fun a => (J:ℝ)*M/(N a:ℝ)) l (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul ((J:ℝ)*M)
    exact (tendsto_order.1 hlim).2 (ε/3) he
  filter_upwards [hM,hP,hSmall,hN.eventually (eventually_ge_atTop (max J 1))] with a ha hpa hsa hn
  have hJN : J ≤ N a := (le_max_left _ _).trans hn
  have hnpos : 0 < N a := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right J 1).trans hn)
  have hnreal : 0 < (N a:ℝ) := by exact_mod_cast hnpos
  have hnc : (N a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
  have hinit : (∑ j ∈ Finset.range J, ‖F a j-C‖) ≤ (J:ℝ)*M := by
    calc
      _ ≤ ∑ _ ∈ Finset.range J, M := Finset.sum_le_sum fun j _ => ha j
      _ = _ := by simp [nsmul_eq_mul]
  have htail : (∑ j ∈ Finset.range (N a-J), ‖F a (J+j)-C‖) ≤ ((N a-J:ℕ):ℝ)*(ε/3) := by
    calc
      _ ≤ ∑ _ ∈ Finset.range (N a-J), ε/3 := by
        apply Finset.sum_le_sum
        intro j hjr
        have hjlt := Finset.mem_range.mp hjr
        have hob : J+j ≤ N a := by omega
        have hj := hPQ hpa (hJ (J+j) (Nat.le_add_right _ _)) hob
        change dist (F a (J+j)) C < ε/3 at hj
        rw [dist_eq_norm] at hj
        exact hj.le
      _ = _ := by simp [nsmul_eq_mul]
  have hnTail : ((N a-J:ℕ):ℝ) ≤ (N a:ℝ) := by exact_mod_cast Nat.sub_le (N a) J
  have hsum : (∑ j ∈ Finset.range (N a), ‖F a j-C‖) ≤ (J:ℝ)*M+(N a:ℝ)*(ε/3) := by
    conv_lhs => rw [← Nat.add_sub_of_le hJN, Finset.sum_range_add]
    exact add_le_add hinit (htail.trans (mul_le_mul_of_nonneg_right hnTail he.le))
  have hab :
      (∑ j ∈ Finset.range (N a), F a j)/(N a:ℂ)-C =
        (∑ j ∈ Finset.range (N a), (F a j-C))/(N a:ℂ) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp [hnc]
  rw [dist_eq_norm,hab,Complex.norm_div,Complex.norm_natCast]
  calc
    _ ≤ ((J:ℝ)*M+(N a:ℝ)*(ε/3))/(N a:ℝ) :=
      div_le_div_of_nonneg_right ((norm_sum_le _ _).trans hsum) hnreal.le
    _ = (J:ℝ)*M/(N a:ℝ)+ε/3 := by field_simp [hnreal.ne']
    _ < ε := by linarith

end RareTriangularAverage
