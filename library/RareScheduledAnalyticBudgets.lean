module

public import RareInteriorSchedule

@[expose] public section

open Filter Set
open scoped Topology
namespace RareInteriorSchedule
open RareBlockBudgets

theorem scheduled_analytic_budgets {q H p : ℝ} (hq : 0<q) (hq1 : q<1) (hH : 0≤H) (hp : 1<p)
    (n : ℝ → ℕ) (ρ h : ℝ → ℝ) {τ : ℝ}
    (hT : Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (hρ : ∀ᶠ a in 𝓝[>] (0:ℝ), a^2≤ρ a) (hE : ∀ᶠ a in 𝓝[>] (0:ℝ), h a∈Icc 0 H)
    (hρB : Tendsto (fun a => (block a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    let B := block
    let D := strip (2/(-Real.log q))
    let m (a : ℝ) := n a/B a
    let u (a : ℝ) := h a*a
    Tendsto (fun a => u a/(1-q+u a)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun a => (n a:ℝ)*u a*q^(D a)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun a => ((m a:ℝ)+2)*(D a:ℝ)^2*(u a)^2) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun a => (B a:ℝ)*u a) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun a => ((m a:ℝ)+2)*(u a*(B a:ℝ))^(2*p)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun a => ((m a:ℝ)+2)*(D a:ℝ)^2*ρ a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  dsimp only
  let B := block
  let D := strip (2/(-Real.log q))
  let m (a : ℝ) := n a/B a
  let u (a : ℝ) := h a*a
  have J := actual_schedule hq hq1 hH hp n h ρ hT hρ hE
  have hp0 : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 0<a := self_mem_nhdsWithin
  have ha : Tendsto (fun a : ℝ => H*a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [id_eq,mul_zero] using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0)).const_mul H
  have hu : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ha
    · filter_upwards [hp0,hE] with a ha he
      exact mul_nonneg he.1 ha.le
    · filter_upwards [hp0,hE] with a ha he
      exact mul_le_mul_of_nonneg_right he.2 ha.le
  have hf : Tendsto (fun a => u a/(1-q+u a)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have e : (1-q : ℝ)+0≠0 := by linarith
    change Tendsto (u / (fun a => 1-q+u a)) (𝓝[>] (0:ℝ)) (𝓝 0)
    simpa only [Pi.div_apply,zero_div] using hu.div (hu.const_add (1-q)) e
  have huB : Tendsto (fun a => u a*(B a:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) := J.1
  have hB0 : Tendsto (fun a => (B a:ℝ)*u a) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa [mul_comm] using huB
  have huD : Tendsto (fun a => (D a:ℝ)*u a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hB0
    · filter_upwards [hp0,hE] with a ha he
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg he.1 ha.le)
    · filter_upwards [geometry hq hq1,hp0,hE] with a hg ha he
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show D a≤B a by
        dsimp [D,B]; omega)) (mul_nonneg he.1 ha.le)
  have hc : 0≤2/(-Real.log q) := div_nonneg (by norm_num) (neg_nonneg.mpr (Real.log_neg hq hq1).le)
  have hDρ : Tendsto (fun a => (D a:ℝ)^2*ρ a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have L := (strip_fraction hc).mul hρB
    refine (by simpa only [zero_mul] using L :
      Tendsto (fun a => (D a:ℝ)^2/(B a:ℝ)*((B a:ℝ)*ρ a)) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [geometry hq hq1] with a ha
    have hb : (B a:ℝ)≠0 := Nat.cast_ne_zero.mpr ha.1.ne'
    field_simp
  have hup : Tendsto (fun a => (u a*(B a:ℝ))^(2*p)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hpp : 0<2*p := by linarith
    simpa only [Function.comp_def,Real.zero_rpow hpp.ne'] using
      ((Real.continuousAt_rpow_const (x := 0) (2*p) (Or.inr hpp.le)).tendsto.comp huB)
  refine ⟨hf,by simpa only [mul_assoc] using J.2.1,?_,hB0,?_,?_⟩
  · have h := (J.2.2.1).add ((huD.pow 2).const_mul 2)
    simpa only [zero_pow (by decide : 2≠0),mul_zero,add_zero] using h.congr'
      (Eventually.of_forall (fun a => by change _ = ((m a:ℝ)+2)*(D a:ℝ)^2*(u a)^2; ring))
  · have h := J.2.2.2.1.add (hup.const_mul 2)
    simpa only [mul_zero,add_zero] using h.congr'
      (Eventually.of_forall (fun a => by change _ = ((m a:ℝ)+2)*(u a*(B a:ℝ))^(2*p); ring))
  · have h := J.2.2.2.2.add (hDρ.const_mul 2)
    simpa only [mul_zero,add_zero] using h.congr'
      (Eventually.of_forall (fun a => by change _ = ((m a:ℝ)+2)*(D a:ℝ)^2*ρ a; ring))
end RareInteriorSchedule
