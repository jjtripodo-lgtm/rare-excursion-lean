module

public import RareStationaryResized
public import RareStationaryCharacteristicProduct

@[expose] public section

open Filter Set
open scoped Topology
namespace RareInteriorSchedule
open RareBlockBudgets

noncomputable def interior (q a : ℝ) : ℕ := block a - strip (2/(-Real.log q)) a

theorem strip_ratio {c : ℝ} (hc : 0≤c) :
    Tendsto (fun a => (strip c a:ℝ)/(block a:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (strip_fraction hc)
  · exact Eventually.of_forall (fun a => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · apply Eventually.of_forall
    intro a
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    cases h : strip c a with
    | zero => simp
    | succ j =>
      simp only [Nat.cast_succ]
      nlinarith only [Nat.cast_nonneg (α := ℝ) j, sq_nonneg (j:ℝ)]

theorem geometry {q : ℝ} (hq : 0<q) (hq1 : q<1) :
    ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 0<block a ∧
      2*strip (2/(-Real.log q)) a ≤ block a := by
  have hc : 0≤2/(-Real.log q) := div_nonneg (by norm_num) (neg_nonneg.mpr (Real.log_neg hq hq1).le)
  have e := strip_ratio hc
  filter_upwards [RareHeavyActualDeletion.manuscript_depth_diverges.eventually
    (eventually_gt_atTop 0),e.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with a hB hda
  have hb : 0<(block a:ℝ) := by exact_mod_cast hB
  have hs := (div_lt_iff₀ hb).1 hda
  refine ⟨hB,?_⟩
  exact_mod_cast (show (2:ℝ)*(strip (2/(-Real.log q)) a:ℝ) ≤ (block a:ℝ) by linarith)

theorem retained_diverges {q : ℝ} (hq : 0<q) (hq1 : q<1) :
    Tendsto (interior q) (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.2
  intro j
  filter_upwards [geometry hq hq1,RareHeavyActualDeletion.manuscript_depth_diverges.eventually
    (eventually_ge_atTop (2*j))] with a ha hb
  unfold interior
  omega

theorem retained_fraction {q : ℝ} (hq : 0<q) (hq1 : q<1) :
    Tendsto (fun a => (interior q a:ℝ)/(block a:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hc : 0≤2/(-Real.log q) := div_nonneg (by norm_num) (neg_nonneg.mpr (Real.log_neg hq hq1).le)
  have h := (strip_ratio hc).const_sub (1:ℝ)
  refine (by simpa only [sub_zero] using h :
    Tendsto (fun a => 1-(strip (2/(-Real.log q)) a:ℝ)/(block a:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 1)).congr' ?_
  filter_upwards [geometry hq hq1] with a ha
  have hb : (block a:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.1.ne'
  have hle : strip (2/(-Real.log q)) a ≤ block a := by omega
  rw [interior,Nat.cast_sub hle,sub_div,div_self hb]

theorem retained_exposure {q : ℝ} (hq : 0<q) (hq1 : q<1)
    (n : ℝ → ℕ) (ρ : ℝ → ℝ) {τ : ℝ}
    (hR : Tendsto (fun a => (block a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hT : Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (hρ : ∀ᶠ a in 𝓝[>] (0:ℝ), 0≤ρ a) :
    Tendsto (fun a => (n a/block a:ℕ)*(interior q a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ) := by
  have h := (RareStationaryCharacteristicProduct.complete_blocks n block ρ hR hT hρ
    ((geometry hq hq1).mono fun a ha => ha.1)).mul (retained_fraction hq hq1)
  refine (by simpa only [mul_one] using h :
    Tendsto (fun a => ((n a/block a:ℕ)*(block a:ℝ)*ρ a)*((interior q a:ℝ)/(block a:ℝ)))
      (𝓝[>] (0:ℝ)) (𝓝 τ)).congr' ?_
  filter_upwards [geometry hq hq1] with a ha
  have hb : (block a:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.1.ne'
  field_simp

end RareInteriorSchedule
