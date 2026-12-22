module

public import RareGroupAccepted
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

open scoped BigOperators
namespace RareGroupLinearization

theorem zero_coefficient {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (s : ℕ) :
    0 ≤ (1-a)^s - (1-(s:ℝ)*a) ∧
    (1-a)^s - (1-(s:ℝ)*a) ≤ ((s:ℝ)*a)^2/2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have e : (1-a)^(s+1)-(1-((s+1:ℕ):ℝ)*a) =
      ((1-a)^s - (1-(s:ℝ)*a))*(1-a)+(s:ℝ)*a^2 := by
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [e]
    constructor
    · exact add_nonneg (mul_nonneg ih.1 (sub_nonneg.mpr ha')) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    · calc
        _ ≤ ((1-a)^s - (1-(s:ℝ)*a)) + (s:ℝ)*a^2 :=
          add_le_add (mul_le_of_le_one_right ih.1 (show 1-a ≤ 1 by linarith)) le_rfl
        _ ≤ ((s:ℝ)*a)^2/2 + (s:ℝ)*a^2 := add_le_add ih.2 le_rfl
        _ ≤ _ := by norm_num [Nat.cast_succ]; nlinarith [sq_nonneg a]

theorem singleton_deficit {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    {ι : Type*} (marks : Finset ι) (s : ℕ)
    (f : ι → ℕ) (hf : ∀ i ∈ marks, f i ≤ s)
    (z : ι → ℝ) (hz : ∀ i ∈ marks, 0 ≤ z i) :
    let U := ∑ i ∈ marks, z i
    let W := ∑ i ∈ marks, a*(1-a)^(f i)*z i
    0 ≤ a*U-W ∧ a*U-W ≤ a^2*(s:ℝ)*U := by
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hw (i : ι) (hi : i ∈ marks) :
      0 ≤ a*z i-a*(1-a)^(f i)*z i ∧
      a*z i-a*(1-a)^(f i)*z i ≤ (a^2*(s:ℝ))*z i := by
    have h₁ : 0 ≤ 1-(1-a)^(f i) :=
      sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
    have h₂ : 1-(1-a)^(f i) ≤ (s:ℝ)*a := by
      calc
        _ ≤ (f i : ℝ)*a := by linarith [(zero_coefficient ha ha' (f i)).1]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hf i hi) ha
    rw [show a*z i-a*(1-a)^(f i)*z i = a*(1-(1-a)^(f i))*z i by ring]
    refine ⟨mul_nonneg (mul_nonneg ha h₁) (hz i hi),?_⟩
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ ha) (hz i hi)
    convert hh using 1
    ring
  exact ⟨Finset.sum_nonneg fun i hi => (hw i hi).1,
    Finset.sum_le_sum fun i hi => (hw i hi).2⟩

theorem multiple_budget {x : ℝ} (hx : 0 ≤ x) (s : ℕ) (hsmall : (s:ℝ)*x ≤ 1/2) :
    (∑ k ∈ Finset.Ico 2 (s+1), (s.choose k : ℝ)*x^k) ≤ 2*((s:ℝ)*x)^2 := by
  have hpos : 0 ≤ (s:ℝ)*x := mul_nonneg (Nat.cast_nonneg _) hx
  calc
    _ ≤ ∑ k ∈ Finset.Ico 2 (s+1), ((s:ℝ)*x)^k := by
      apply Finset.sum_le_sum
      intro k _
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow s k) (pow_nonneg hx _)
    _ ≤ ((s:ℝ)*x)^2/(1-(s:ℝ)*x) := geom_sum_Ico_le_of_lt_one hpos (by linarith)
    _ ≤ _ := by
      apply (div_le_iff₀ (show 0 < 1-(s:ℝ)*x by linarith)).mpr
      nlinarith [mul_nonneg (show 0 ≤ 1-2*((s:ℝ)*x) by linarith)
        (sq_nonneg ((s:ℝ)*x))]

/-- Assemble the no-start, singleton deficiency, and multiple-start estimates
in an arbitrary normed space, for application to the raw Lp density. -/
theorem norm_error {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Finset ι) {a K : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hK : 0 ≤ K)
    (hsmall : (G.card:ℝ)*(a*K) ≤ 1/2) (baseline L : E) (hb : ‖baseline‖ ≤ 1)
    (Z deficit : ι → E) (multiple : Finset ι → E)
    (hsingle : ∀ i ∈ G, ‖deficit i‖ ≤ a^2*(G.card:ℝ)*K)
    (hmulti : ∀ S ∈ G.powerset, 2 ≤ S.card → ‖multiple S‖ ≤ (a*K)^S.card)
    (hL : L = (1-a)^G.card • baseline + (∑ i ∈ G, (a • Z i-deficit i)) +
      ∑ k ∈ Finset.Ico 2 (G.card+1), ∑ S ∈ G.powersetCard k, multiple S) :
    ‖L - (baseline + ∑ i ∈ G, a • (Z i-baseline))‖ ≤
      (1/2+K+2*K^2)*((G.card:ℝ)*a)^2 := by
  let s := G.card
  let M := ∑ k ∈ Finset.Ico 2 (s+1), ∑ S ∈ G.powersetCard k, multiple S
  have hM : ‖M‖ ≤ 2*((s:ℝ)*(a*K))^2 := by
    apply (norm_sum_le _ _).trans
    apply LE.le.trans _ (multiple_budget (mul_nonneg ha hK) s hsmall)
    apply Finset.sum_le_sum
    intro k hk
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _S ∈ G.powersetCard k, (a*K)^k := by
        apply Finset.sum_le_sum
        intro S hS
        have hh := Finset.mem_powersetCard.mp hS
        simpa only [hh.2] using hmulti S (Finset.mem_powerset.mpr hh.1)
          (hh.2 ▸ (Finset.mem_Ico.mp hk).1)
      _ = _ := by simp [Finset.card_powersetCard,s]
  have hD : ‖∑ i ∈ G, deficit i‖ ≤ K*((s:ℝ)*a)^2 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hsingle).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    dsimp only [s]
    ring
  have hB : ‖((1-a)^s-(1-(s:ℝ)*a)) • baseline‖ ≤ ((s:ℝ)*a)^2/2 := by
    have h := zero_coefficient ha ha' s
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1]
    exact (mul_le_of_le_one_right h.1 hb).trans h.2
  have hconst : (∑ _i ∈ G, a • baseline) = ((s:ℝ)*a) • baseline := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, mul_smul]
  have he : L-(baseline+∑ i ∈ G, a • (Z i-baseline)) =
      ((1-a)^s-(1-(s:ℝ)*a)) • baseline - (∑ i ∈ G, deficit i) + M := by
    rw [hL]
    simp_rw [smul_sub, Finset.sum_sub_distrib, hconst, sub_smul, one_smul]
    dsimp only [M,s]
    abel
  rw [he]
  calc
    _ ≤ ‖((1-a)^s-(1-(s:ℝ)*a)) • baseline - (∑ i ∈ G, deficit i)‖ + ‖M‖ := norm_add_le _ _
    _ ≤ _ := by
      have hh := add_le_add ((norm_sub_le _ _).trans (add_le_add hB hD)) hM
      convert hh using 1
      ring

end RareGroupLinearization
