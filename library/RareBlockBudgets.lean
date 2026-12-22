module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Filter Set
open scoped Topology
noncomputable section
namespace RareBlockBudgets

def ℓ (a : ℝ) := Real.log a⁻¹
def block (a : ℝ) : ℕ := ⌈(ℓ a)^5⌉₊
def strip (c a : ℝ) : ℕ := ⌈c*ℓ a⌉₊

theorem log_tends : Tendsto ℓ (𝓝[>] (0:ℝ)) atTop :=
  Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

theorem power_log {r : ℝ} (hr : 0 < r) (p : ℝ) :
    Tendsto (fun a : ℝ => a^r*(ℓ a)^p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero p (neg_lt_zero.mpr hr)).tendsto_div_nhds_zero
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with a ha ha1
  have hapos : 0 < a := ha
  change |Real.log a|^p/a^(-r) = a^r*(Real.log a⁻¹)^p
  rw [Real.log_inv,abs_of_nonpos (Real.log_nonpos hapos.le ha1.le),
    Real.rpow_neg hapos.le,div_inv_eq_mul,mul_comm]

theorem block_bounds {a : ℝ} (ha : 1 ≤ ℓ a) :
    (ℓ a)^5 ≤ (block a : ℝ) ∧ (block a : ℝ) ≤ 2*(ℓ a)^5 := by
  have h := one_le_pow₀ ha (n := 5)
  have hp : 0 ≤ (ℓ a)^5 := by linarith
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one hp).le.trans (by linarith)⟩

theorem strip_bound {c a : ℝ} (hc : 0 ≤ c) (ha : 1 ≤ ℓ a) :
    (strip c a : ℝ) ≤ (c+1)*ℓ a := by
  have h : 0 ≤ c*ℓ a := mul_nonneg hc (by linarith)
  calc
    _ ≤ c*ℓ a+1 := (Nat.ceil_lt_add_one h).le
    _ ≤ _ := by nlinarith

theorem terminal : Tendsto (fun a : ℝ => a*(block a : ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (power_log (show (0:ℝ)<1 by norm_num) 5).const_mul (2:ℝ)
  have hf : Tendsto (fun a : ℝ => 2*(a*(ℓ a)^5)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Real.rpow_one,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast,mul_zero] using h
  refine squeeze_zero_norm' ?_ hf
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
    log_tends.eventually (eventually_ge_atTop 1)] with a ha hlog
  have ha0 : 0 ≤ a := (show 0 < a from ha).le
  rw [Real.norm_of_nonneg (mul_nonneg ha0 (Nat.cast_nonneg _)),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (block_bounds hlog).2 ha0

theorem strip_fraction {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun a : ℝ => (strip c a : ℝ)^2/(block a : ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h0 := (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (show 3 ≠ 0 by norm_num)).comp log_tends)).const_mul ((c+1)^2)
  have hf : Tendsto (fun a : ℝ => (c+1)^2/((ℓ a)^3)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [div_eq_mul_inv] using h0
  refine squeeze_zero_norm' ?_ hf
  filter_upwards [log_tends.eventually (eventually_ge_atTop 1)] with a ha
  have hp : 0 < ℓ a := zero_lt_one.trans_le ha
  have qb := block_bounds ha
  have hb : 0 < (block a : ℝ) := (pow_pos hp _).trans_le qb.1
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hb.le)]
  have hn := pow_le_pow_left₀ (Nat.cast_nonneg (strip c a)) (strip_bound hc ha) 2
  calc
    _ ≤ ((c+1)*ℓ a)^2/(block a : ℝ) := div_le_div_of_nonneg_right hn hb.le
    _ ≤ ((c+1)*ℓ a)^2/(ℓ a)^5 := div_le_div_of_nonneg_left (by positivity) (pow_pos hp _) qb.1
    _ = _ := by field_simp [hp.ne']

theorem cap_decay {q a : ℝ} (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (ha1 : a ≤ 1) :
    q^(strip (2/(-Real.log q)) a) ≤ a^2 := by
  let c := 2/(-Real.log q)
  have hc : 0 < c := div_pos (by norm_num) (neg_pos.mpr (Real.log_neg hq hq1))
  have hl : 0 ≤ ℓ a := Real.log_nonneg ((one_le_inv₀ ha).2 ha1)
  have hce := Nat.le_ceil (c * ℓ a)
  rw [← Real.rpow_natCast]
  refine (Real.rpow_le_rpow_of_exponent_ge hq hq1.le hce).trans_eq ?_
  rw [Real.rpow_def_of_pos hq, ℓ,Real.log_inv,← Real.rpow_natCast  a 2,
    Real.rpow_def_of_pos ha,Nat.cast_ofNat]
  congr 1
  have hm : Real.log q ≠ 0 := (Real.log_neg hq hq1).ne
  unfold c
  field_simp [hm]

theorem linearization {p : ℝ} (hp : 1 < p) :
    Tendsto (fun a : ℝ => a^(2*p-2)*(block a : ℝ)^(2*p)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hp0 : 0 < 2*p := by linarith
  have hr : 0 < 2*p-2 := by linarith
  have h := (power_log hr (5*(2*p))).const_mul (2^(2*p))
  have hf : Tendsto (fun a : ℝ => 2^(2*p)*(a^(2*p-2)*(ℓ a)^(5*(2*p))))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using h
  refine squeeze_zero_norm' ?_ hf
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
    log_tends.eventually (eventually_ge_atTop 1)] with a ha hl
  have ha0 : 0 ≤ a := (show 0 < a from ha).le
  have hol : 0 ≤ ℓ a := zero_le_one.trans hl
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ha0 _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
  calc
    _ ≤ a^(2*p-2)*(2*(ℓ a)^5)^(2*p) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (block_bounds hl).2 hp0.le)
        (Real.rpow_nonneg ha0 _)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hol _)]
      rw [← Real.rpow_natCast,← Real.rpow_mul hol,Nat.cast_ofNat]
      ring

theorem aggregate {q H K : ℝ} (hq : 0 < q) (hq1 : q < 1) (hH : 0 ≤ H)
    {p : ℝ} (hp : 1 < p) (n N : ℝ → ℕ) (h ρ : ℝ → ℝ)
    (hEx : ∀ᶠ a in 𝓝[>] (0:ℝ), (n a:ℝ)*a^2 ≤ K ∧ (n a:ℝ)*ρ a ≤ K ∧
      0 ≤ ρ a ∧ h a ∈ Icc 0 H ∧ N a ≤ n a)
    (hNum : ∀ᶠ a in 𝓝[>] (0:ℝ), (N a:ℝ)*(block a:ℝ) ≤ n a) :
    let c := 2/(-Real.log q)
    Tendsto (fun a => h a*a*(block a : ℝ)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a => (n a:ℝ)*h a*a*q^(strip c a)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a => (N a:ℝ)*(strip c a:ℝ)^2*(h a*a)^2) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a => (N a:ℝ)*(h a*a*(block a:ℝ))^(2*p)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a => (N a:ℝ)*(strip c a:ℝ)^2*ρ a) (𝓝[>] 0) (𝓝 0) := by
  dsimp only
  let c := 2/(-Real.log q)
  have hc : 0 < c := div_pos (by norm_num) (neg_pos.mpr (Real.log_neg hq hq1))
  have hp0 : 0 < 2*p := by linarith
  have hDom : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a ≤ 1 ∧ 1 ≤ ℓ a :=
    (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and <|
      (((eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds).mono
        (fun a ha => ha.le)).and (log_tends.eventually (eventually_ge_atTop 1))
  have hTerm : Tendsto (fun a : ℝ => H*(a*(block a:ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using terminal.const_mul H
  have hCap : Tendsto (fun a : ℝ => (H*K)*a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul (H*K)
  have hStrip : Tendsto (fun a : ℝ => (K*H^2)*((strip c a : ℝ)^2/(block a:ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (strip_fraction hc.le).const_mul (K*H^2)
  have hLin : Tendsto (fun a : ℝ => (K*H^(2*p))*(a^(2*p-2)*(block a:ℝ)^(2*p)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (linearization hp).const_mul (K*H^(2*p))
  have hRho : Tendsto (fun a : ℝ => K*((strip c a : ℝ)^2/(block a:ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (strip_fraction hc.le).const_mul K
  refine ⟨squeeze_zero_norm' ?_ hTerm,squeeze_zero_norm' ?_ hCap,squeeze_zero_norm' ?_ hStrip,
     squeeze_zero_norm' ?_ hLin,squeeze_zero_norm' ?_ hRho⟩
  · filter_upwards [hEx,hDom] with a hE ha
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hE.2.2.2.1.1 ha.1.le) (Nat.cast_nonneg _)),
      mul_assoc]
    exact mul_le_mul_of_nonneg_right hE.2.2.2.1.2 (mul_nonneg ha.1.le (Nat.cast_nonneg _))
  · filter_upwards [hEx,hDom] with a hE ha
    have hh0 : 0 ≤ h a := hE.2.2.2.1.1
    have hH' : h a ≤ H := hE.2.2.2.1.2
    have ha0 : 0 ≤ a := ha.1.le
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n a:ℝ)*h a*a*q^(strip c a))]
    calc
      _ ≤ (n a:ℝ)*H*a*a^2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hH' (Nat.cast_nonneg _)) ha0)
          (cap_decay hq hq1 ha.1 ha.2.1) (pow_nonneg hq.le _) (by positivity)
      _ = H*((n a:ℝ)*a^2)*a := by ring
      _ ≤ _ := by gcongr; exact hE.1
  · filter_upwards [hEx,hDom,hNum] with a hE ha hN
    have hb : 0 < (block a:ℝ) := (pow_pos (zero_lt_one.trans_le ha.2.2) 5).trans_le (block_bounds ha.2.2).1
    have hNb : (N a:ℝ) ≤ (n a:ℝ)/(block a:ℝ) := (le_div_iff₀ hb).2 hN
    have hh0 : 0 ≤ h a := hE.2.2.2.1.1
    have hH' : h a ≤ H := hE.2.2.2.1.2
    have ha0 : 0 ≤ a := ha.1.le
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (N a:ℝ)*(strip c a:ℝ)^2*(h a*a)^2)]
    calc
      _ ≤ ((n a:ℝ)/(block a:ℝ))*(strip c a:ℝ)^2*(H*a)^2 := by gcongr
      _ = ((n a:ℝ)*a^2)*H^2*((strip c a:ℝ)^2/(block a:ℝ)) := by ring
      _ ≤ _ := by gcongr; exact hE.1
  · filter_upwards [hEx,hDom] with a hE ha
    have hh0 : 0 ≤ h a := hE.2.2.2.1.1
    have hH' : h a ≤ H := hE.2.2.2.1.2
    have hN : (N a:ℝ) ≤ n a := by exact_mod_cast hE.2.2.2.2
    have ha0 := ha.1.le
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg hh0 ha0) (Nat.cast_nonneg _)) _))]
    calc
      _ ≤ (n a:ℝ)*(H*a*(block a:ℝ))^(2*p) := by
        apply mul_le_mul hN _ (Real.rpow_nonneg (by positivity) _) (Nat.cast_nonneg _)
        exact Real.rpow_le_rpow (by positivity) (by gcongr) hp0.le
      _ = ((n a:ℝ)*a^2)*H^(2*p)*(a^(2*p-2)*(block a:ℝ)^(2*p)) := by
        rw [Real.mul_rpow (mul_nonneg hH ha0) (Nat.cast_nonneg _),Real.mul_rpow hH ha0,
          show a^(2*p) = a^2*a^(2*p-2) by
            rw [← Real.rpow_natCast, ← Real.rpow_add ha.1,Nat.cast_ofNat]
            congr 1; ring]
        ring
      _ ≤ _ := by
        gcongr
        exact hE.1
  · filter_upwards [hEx,hDom,hNum] with a hE ha hN
    have hρ : 0 ≤ ρ a := hE.2.2.1
    have hb : 0 < (block a:ℝ) := (pow_pos (zero_lt_one.trans_le ha.2.2) 5).trans_le (block_bounds ha.2.2).1
    have hNb : (N a:ℝ) ≤ (n a:ℝ)/(block a:ℝ) := (le_div_iff₀ hb).2 hN
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (N a:ℝ)*(strip c a:ℝ)^2*ρ a)]
    calc
      _ ≤ ((n a:ℝ)/(block a:ℝ))*(strip c a:ℝ)^2*ρ a := by gcongr
      _ = ((n a:ℝ)*ρ a)*((strip c a:ℝ)^2/(block a:ℝ)) := by ring
      _ ≤ _ := by gcongr; exact hE.2.1

theorem exposure_bounds (n : ℝ → ℕ) (ρ : ℝ → ℝ) {τ : ℝ}
    (ht : Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (hm : ∀ᶠ a : ℝ in 𝓝[>] 0, a^2 ≤ ρ a) :
    ∃ K, ∀ᶠ a : ℝ in 𝓝[>] 0, (n a:ℝ)*a^2 ≤ K ∧ (n a:ℝ)*ρ a ≤ K ∧ 0 ≤ ρ a := by
  refine ⟨τ+1,?_⟩
  filter_upwards [hm,(tendsto_order.1 ht).2 (τ+1) (by linarith)] with a ha hτ
  exact ⟨(mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans hτ.le,hτ.le,
    (sq_nonneg a).trans ha⟩

theorem heavy_exposure_lower {k : ℝ} (hk : k ≤ 2) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, a^2 ≤ a^k := by
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with a ha ha1
  rw [← Real.rpow_natCast,show ((2:ℕ):ℝ) = 2 by norm_num]
  exact Real.rpow_le_rpow_of_exponent_ge ha ha1.le hk

theorem critical_exposure_lower : ∀ᶠ a : ℝ in 𝓝[>] 0, a^2 ≤ a^2 * ℓ a := by
  filter_upwards [log_tends.eventually (eventually_ge_atTop 1)] with a ha
  simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (sq_nonneg a)

theorem actual_schedule {q H : ℝ} (hq : 0 < q) (hq1 : q < 1) (hH : 0 ≤ H)
    {p : ℝ} (hp : 1 < p) (n : ℝ → ℕ) (h ρ : ℝ → ℝ) {τ : ℝ}
    (hT : Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (hρ : ∀ᶠ a in 𝓝[>] (0:ℝ), a^2 ≤ ρ a)
    (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a ∈ Icc 0 H) :
    let c := 2/(-Real.log q)
    let N := fun a => n a / block a
    Tendsto (fun a => h a*a*(block a : ℝ)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a => (n a:ℝ)*h a*a*q^(strip c a)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a => (N a:ℝ)*(strip c a:ℝ)^2*(h a*a)^2) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a => (N a:ℝ)*(h a*a*(block a:ℝ))^(2*p)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a => (N a:ℝ)*(strip c a:ℝ)^2*ρ a) (𝓝[>] 0) (𝓝 0) := by
  let N := fun a => n a / block a
  obtain ⟨K,hK⟩ := exposure_bounds n ρ hT hρ
  apply aggregate hq hq1 hH hp n N h ρ (K := K)
  · filter_upwards [hK,hE] with a hK' hE'
    exact ⟨hK'.1,hK'.2.1,hK'.2.2,hE',Nat.div_le_self _ _⟩
  · apply Eventually.of_forall
    intro a
    exact_mod_cast Nat.div_mul_le_self (n a) (block a)

end RareBlockBudgets
end
