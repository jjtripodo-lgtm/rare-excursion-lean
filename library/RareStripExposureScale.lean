module

public import RareStationaryStripBounds
public import RareBlockBudgets

@[expose] public section

open Filter Set
open scoped Topology
namespace RareStripExposureScale

theorem heavy_scaled {a D H t k : ℝ} (ha : 0<a) (ha1 : a≤1) (hD : 1≤D)
    (hH : 1≤H) (ht : 0≤t) (htD : t≤H*D) (hk : 0<k) (hk2 : k≤2) :
    (t*a)^2 ≤ (H^2*D^2)*a^k ∧ (t*a)^k ≤ (H^2*D^2)*a^k := by
  have hd : 1≤H*D := one_le_mul_of_one_le_of_one_le hH hD
  have hA : a^2 ≤ a^k := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge ha ha1 hk2
  have hT : t^2 ≤ (H*D)^2 := sq_le_sq' (by linarith) htD
  constructor
  · calc
      (t*a)^2 = t^2*a^2 := mul_pow _ _ _
      _ ≤ (H*D)^2*a^k := mul_le_mul hT hA (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  · rw [Real.mul_rpow ht ha.le,← mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow ht htD hk.le).trans (by
        simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hd hk2))
      (Real.rpow_nonneg ha.le _)

theorem critical_scaled {a D H t : ℝ} (ha : 0<a) (hla : 1≤RareBlockBudgets.ℓ a)
    (hD : 1≤D) (hH : 1≤H) (ht : 0<t) (htD : t≤H*D) :
    (t*a)^2 ≤ H^2*D^2*(a^2*RareBlockBudgets.ℓ a) ∧
      (t*a)^2*Real.log (t*a)⁻¹ ≤
        (2*H^2*D^2)*(a^2*RareBlockBudgets.ℓ a) := by
  have ht2 : t^2≤H^2*D^2 := by
    rw [← mul_pow]
    exact sq_le_sq' (by linarith [mul_nonneg (zero_le_one.trans hH) (zero_le_one.trans hD)]) htD
  have hD2 : 1≤D^2 := one_le_pow₀ hD
  have hH2 : 1≤H^2 := one_le_pow₀ hH
  have hcoef : 1≤H^2*D^2 := one_le_mul_of_one_le_of_one_le hH2 hD2
  have hmain : t^2*RareBlockBudgets.ℓ a ≤ H^2*D^2*RareBlockBudgets.ℓ a :=
    mul_le_mul_of_nonneg_right ht2 (by linarith)
  have hrest : t^2*Real.log t⁻¹ ≤ 1 := by
    by_cases hh : 1≤t
    · have h := Real.log_nonpos (inv_pos.mpr ht).le ((inv_le_one₀ ht).2 hh)
      exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h).trans zero_le_one
    · have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
      have hu := mul_le_mul_of_nonneg_left hl (sq_nonneg t)
      have e : t^2*(t⁻¹-1)=t-t^2 := by field_simp
      rw [e] at hu
      exact hu.trans (by nlinarith only [sq_nonneg t,lt_of_not_ge hh])
  have hrest' : t^2*Real.log t⁻¹ ≤ H^2*D^2*RareBlockBudgets.ℓ a :=
    hrest.trans (one_le_mul_of_one_le_of_one_le hcoef hla)
  constructor
  · rw [mul_pow]
    exact mul_le_mul ht2 (by nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hla)])
      (sq_nonneg _) (by positivity)
  · rw [mul_inv,Real.log_mul (inv_ne_zero ht.ne') (inv_ne_zero ha.ne')]
    change (t*a)^2*(Real.log t⁻¹+RareBlockBudgets.ℓ a) ≤ _
    calc
      _ = (t^2*Real.log t⁻¹+t^2*RareBlockBudgets.ℓ a)*a^2 := by ring
      _ ≤ (H^2*D^2*RareBlockBudgets.ℓ a+H^2*D^2*RareBlockBudgets.ℓ a)*a^2 :=
        mul_le_mul_of_nonneg_right (add_le_add hrest' hmain) (sq_nonneg _)
      _ = _ := by ring

theorem regular_scaled {a D H t : ℝ} (_hD : 0≤D) (_hH : 0≤H) (ht : 0≤t) (htD : t≤H*D) :
    (t*a)^2 ≤ (H^2*D^2)*a^2 := by
  calc
    (t*a)^2 = t^2*a^2 := mul_pow _ _ _
    _ ≤ (H*D)^2*a^2 := mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [mul_nonneg _hH _hD]) htD) (sq_nonneg _)
    _ = _ := by ring


theorem strip_schedule_to_zero
    {q H K : ℝ} (hq : 0<q) (hq1 : q<1) (hH : 0≤H) (_hK : 0≤K)
    (n : ℝ → ℕ) (ρ h : ℝ → ℝ) {τ : ℝ}
    (hT : Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (hρ : ∀ᶠ a in 𝓝[>] 0, a^2≤ρ a) (hE : ∀ᶠ a in 𝓝[>] 0, h a∈Icc 0 H)
    (Err : ℝ → ℕ → ℝ)
    (hErr : ∀ᶠ a in 𝓝[>] 0, ∀ i∈Finset.range (n a/RareBlockBudgets.block a),
      0≤Err a i ∧ Err a i≤K*(RareBlockBudgets.strip (2/(-Real.log q)) a:ℝ)^2*ρ a) :
    Tendsto (fun a => 2*Real.sqrt (∑ i ∈ Finset.range (n a/RareBlockBudgets.block a), Err a i))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let B := RareBlockBudgets.block
  let D := RareBlockBudgets.strip (2/(-Real.log q))
  have Hb := RareBlockBudgets.actual_schedule hq hq1 hH (p := 2) (by norm_num) n h ρ hT hρ hE
  have hmajor : Tendsto (fun a => K*((n a/B a:ℕ)*(D a:ℝ)^2*ρ a)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using Hb.2.2.2.2.const_mul K
  have hS : Tendsto (fun a => ∑ i ∈ Finset.range (n a/B a), Err a i) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hmajor
    · exact hErr.mono fun a ha => Finset.sum_nonneg fun i hi => (ha i hi).1
    · filter_upwards [hErr] with a ha
      calc
        _ ≤ ∑ _i ∈ Finset.range (n a/B a), K*(D a:ℝ)^2*ρ a :=
          Finset.sum_le_sum fun i hi => (ha i hi).2
        _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
  simpa only [B,Function.comp_def,Real.sqrt_zero,mul_zero] using
    ((Real.continuous_sqrt.continuousAt.tendsto.comp hS).const_mul 2)
end RareStripExposureScale
