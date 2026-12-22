module

public import RareGroupComponentLp
public import RareGroupLinearization
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open scoped BigOperators
namespace RareGroupEnvelope
open RareGroupAccepted
theorem component_empty {Y L : Type*} [Fintype L] (p : L → ℝ) (len : L → ℕ)
    (r : Y → ℝ) (a : ℝ) (G : Finset ℕ) (w : ℕ → Y) :
    component p len r a G ∅ w = (1-a)^G.card := by
  classical
  have h (f : ↥(∅ : Finset ℕ) → L) : free G ∅ (lengthFrom len f) = G := by
    simp only [free, Finset.sdiff_empty]
    exact Finset.filter_eq_self.mpr (fun _ _ => by simp [openAt])
  simp [component,h,openAt]

theorem component_singleton {Y L : Type*} [Fintype L] (p : L → ℝ) (len : L → ℕ)
    (r : Y → ℝ) (a : ℝ) (G : Finset ℕ) (i : ℕ) (w : ℕ → Y) :
    component p len r a G {i} w =
      ∑ l, a*(1-a)^(free G {i} (fun j => if j=i then len l else 0)).card *
        (p l * visit r i (len l) w) := by
  classical
  let e : ({x // x ∈ ({i} : Finset ℕ)} → L) ≃ L :=
    Equiv.funUnique _ _
  unfold component
  rw [← e.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro l _
  have hL : lengthFrom len (e.symm l) = fun j => if j=i then len l else 0 := by
    funext j
    by_cases h : j=i <;> simp [lengthFrom,e,h,Equiv.funUnique]
  rw [hL]
  simp [openAt,e,Equiv.funUnique]

theorem component_singleton_deficit {Y L : Type*} [Fintype L] (p : L → ℝ) (hp : ∀ l, 0 ≤ p l)
    (len : L → ℕ) (r : Y → ℝ) (hr : ∀ y, 0 ≤ r y) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (G : Finset ℕ) (i : ℕ) (w : ℕ → Y) :
    0 ≤ a * single p len r i w - component p len r a G {i} w ∧
    a * single p len r i w - component p len r a G {i} w ≤ a^2 * (G.card : ℝ) * single p len r i w := by
  classical
  rw [component_singleton]
  exact RareGroupLinearization.singleton_deficit ha ha' Finset.univ G.card
    (fun l => (free G {i} (fun j => if j=i then len l else 0)).card)
    (fun l _ => Finset.card_le_card (fun j hj => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).1))
    (fun l => p l * visit r i (len l) w)
    (fun l _ => mul_nonneg (hp l) (Finset.prod_nonneg fun _ _ => hr _))
end RareGroupEnvelope

namespace RareGroupClose
theorem split_powerset {ι E : Type*} [AddCommMonoid E] (G : Finset ι) (F : Finset ι → E) :
    ∑ S ∈ G.powerset, F S = F ∅ + (∑ i ∈ G, F {i}) +
      ∑ k ∈ Finset.Ico 2 (G.card+1), ∑ S ∈ G.powersetCard k, F S := by
  classical
  rw [Finset.sum_powerset]
  have h₀ : ∑ S ∈ G.powersetCard 0, F S = F ∅ := by simp
  have h₁ : ∑ S ∈ G.powersetCard 1, F S = ∑ i ∈ G, F {i} := by
    rw [Finset.powersetCard_one]
    exact Finset.sum_map _ _ _
  cases e : G.card with
  | zero =>
    have h := Finset.card_eq_zero.mp e
    subst G
    simp [Finset.Ico_eq_empty_of_le]
  | succ k =>
    have hR : Finset.range (k+1+1) =
        insert 0 (insert 1 (Finset.Ico 2 (k+1+1))) := by ext j; simp; omega
    rw [hR,Finset.sum_insert (by simp),Finset.sum_insert (by simp)]
    rw [h₀,h₁, ← add_assoc]

open RareGroupEnvelope RareGroupComponentLp
theorem group_linearization {Ω Y L : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype L]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (data : ℕ → Ω → Y)
    (md : ∀ j, Measurable (data j)) (hd : iIndepFun data ρ)
    (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (len : L → ℕ)
    (r : Y → ℝ) (mr : Measurable r) (hr : ∀ y, 0 ≤ r y)
    {a K : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hK : 0 ≤ K) (G : Finset ℕ) (n : ℕ)
    (hG : G ⊆ Finset.range n) (hEnd : ∀ i ∈ G, ∀ l, i+len l ≤ n)
    {b : ℝ≥0∞} (hb : 1 ≤ b) (hb' : b ≠ ∞)
    (hsmall : (G.card:ℝ)*(a*K) ≤ 1/2)
    (hZ : ∀ i ∈ G, eLpNorm (fun w => single p len r i (fun j => data j w)) b ρ ≤ ENNReal.ofReal K) :
    eLpNorm ((∑ S ∈ G.powerset, fun w => component p len r a G S (fun j => data j w)) -
      ((fun _ => 1) + ∑ i ∈ G, fun w => a*(single p len r i (fun j => data j w)-1))) b ρ ≤
      ENNReal.ofReal ((1/2+K+2*K^2)*((G.card:ℝ)*a)^2) := by
  classical
  let s := G.card
  let c (S : Finset ℕ) (w : Ω) := component p len r a G S (fun j => data j w)
  let z (i : ℕ) (w : Ω) := single p len r i (fun j => data j w)
  let d (i : ℕ) (w : Ω) := a*z i w - c {i} w
  let u : ℝ := (1-a)^s - (1-(s:ℝ)*a)
  have mD (i : ℕ) : Measurable (d i) := by
    have h (S : Finset ℕ) : Measurable (c S) :=
      (measurable_component p len r mr a G S).comp (Measurable.of_eval md)
    have hz : Measurable (z i) := by
      unfold z single visit
      exact Finset.measurable_sum _ fun l _ => measurable_const.mul
        (Finset.measurable_prod (Finset.range (len l)) fun j _ => mr.comp (md (i+j)))
    exact (measurable_const.mul hz).sub (h {i})
  let M := ∑ k ∈ Finset.Ico 2 (s+1), ∑ S ∈ G.powersetCard k, c S
  have hh : (∑ S ∈ G.powerset, c S) - ((fun (_ : Ω) => (1:ℝ)) + ∑ i ∈ G, fun w => a*(z i w-1)) =
      ((fun _ => u) - (∑ i ∈ G, d i)) + M := by
    rw [split_powerset]
    funext w
    simp only [Pi.sub_apply,Pi.add_apply,Finset.sum_apply]
    simp only [M,Finset.sum_apply]
    simp only [c,d,component_empty,u,s]
    simp_rw [mul_sub,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
    ring
  have h0 : b ≠ 0 := ne_of_gt (zero_lt_one.trans_le hb)
  have hd' (i : ℕ) (hi : i ∈ G) : eLpNorm (d i) b ρ ≤ ENNReal.ofReal (a^2*(s:ℝ)*K) := by
    calc
      _ ≤ eLpNorm ((a^2*(s:ℝ)) • z i) b ρ := by
        apply eLpNorm_mono_real (mD i).aestronglyMeasurable
        intro w
        have h := component_singleton_deficit p hp len r hr a ha ha' G i (fun j => data j w)
        rw [Real.norm_of_nonneg (show 0 ≤ d i w from h.1)]
        exact h.2
      _ ≤ _ := by
        rw [eLpNorm_const_smul,Real.eNorm_eq_ofReal (mul_nonneg (sq_nonneg a) (Nat.cast_nonneg _)),
          ENNReal.ofReal_mul (mul_nonneg (sq_nonneg a) (Nat.cast_nonneg _))]
        exact mul_le_mul_right (hZ i hi) _
  have hD : eLpNorm (∑ i ∈ G,d i) b ρ ≤ ENNReal.ofReal (K*((s:ℝ)*a)^2) := by
    refine (eLpNorm_sum_le hb).trans ((Finset.sum_le_sum hd').trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    dsimp [s]
    ring
  have hM : eLpNorm M b ρ ≤ ENNReal.ofReal (2*((s:ℝ)*(a*K))^2) := by
    apply (eLpNorm_sum_le hb).trans
    apply LE.le.trans _ (ENNReal.ofReal_le_ofReal (RareGroupLinearization.multiple_budget (mul_nonneg ha hK) s hsmall))
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg ha hK) _))]
    apply Finset.sum_le_sum
    intro k hk
    apply (eLpNorm_sum_le hb).trans
    calc
      _ ≤ ∑ S ∈ G.powersetCard k, ENNReal.ofReal ((a*K)^k) := by
        apply Finset.sum_le_sum
        intro S hS
        have hSG := (Finset.mem_powersetCard.mp hS).1
        have hCard := (Finset.mem_powersetCard.mp hS).2
        have h := component_norm ρ data md hd p hp len r mr hr ha ha' G S n
          (hSG.trans hG) (fun i hi => hEnd i (hSG hi)) h0 hb' (fun i hi => hZ i (hSG hi))
        simpa only [c,hCard, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_pow (mul_nonneg ha hK)] using h
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  have hu := RareGroupLinearization.zero_coefficient ha ha' s
  have hU : eLpNorm (fun (_ : Ω) => u) b ρ ≤ ENNReal.ofReal (((s:ℝ)*a)^2/2) := by
    rw [eLpNorm_const u h0 (NeZero.ne ρ),measure_univ,ENNReal.one_rpow,mul_one,Real.eNorm_eq_ofReal hu.1]
    exact ENNReal.ofReal_le_ofReal hu.2
  change eLpNorm ((∑ S ∈ G.powerset, c S) - ((fun _ => 1) + ∑ i ∈ G, fun w => a*(z i w-1))) b ρ ≤ _
  rw [hh]
  refine (eLpNorm_add_le hb).trans (add_le_add ((eLpNorm_sub_le hb).trans (add_le_add hU hD)) hM) |>.trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp [s]
  ring

end RareGroupClose
