module

public import RareActualCappedVisit
public import RareStripConditional

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped MeasureTheory ENNReal Topology
namespace RareActualStripCost
open RareActualCappedVisit RareRawStationaryBlock RareStripConditional RareHellingerProduct RareStripHellinger
noncomputable section

theorem cost_congr_left {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f g v : Ω → ℝ} (h : f =ᵐ[μ] g) : cost μ f v = cost μ g v :=
  integral_congr_ae (h.mono fun _ hx => congrArg (fun a => sqH a _) hx)

theorem positive_visit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (hA : ∀ n, Measurable (A n)) (hi : iIndepFun A μ)
    (hpos : ∀ n x, 0 ≤ A n x) (r : ℝ≥0∞) (hr : r < 1)
    (hm : ∀ n, (∫⁻ x, ENNReal.ofReal (A n x) ∂μ) = r) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᵐ x ∂μ, 0 ≤ Z c 0 (fun j => A j x) := by
  filter_upwards [ExcursionPrefixAE.iid_perpetuity_converges μ A 1 (by norm_num) (by norm_num)
      hA hpos hi r hr (by simpa only [Real.rpow_one] using hm)] with x hx
  have hl : 1 ≤ ∑' n, ∏ j ∈ Finset.range n, A j x := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hx ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have h := Finset.single_le_sum (f := fun k => ∏ j ∈ Finset.range k, A j x)
      (fun b _ => Finset.prod_nonneg (fun j _ => hpos j x))
      (Finset.mem_range.mpr (show 0 < n by omega))
    simpa only [Finset.prod_range_zero] using h
  exact mul_nonneg hc (sub_nonneg.mpr (by simpa [ExcursionPerpetuityAtRoot.perpetuity] using hl))

theorem actual_capped_candidate_cost_le {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ) (hA : ∀ n, Measurable (A n)) (hi : iIndepFun A μ)
    (hpos : ∀ n x, 0 ≤ A n x) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hM : ∀ n, (∫⁻ x, ENNReal.ofReal (A n x) ∂μ) = ENNReal.ofReal q) (d : ℕ)
    {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    let c := (1-q)/q
    cost μ (fun x => 1+u*(cap A c d 0 x-1)) (fun _ => 1) ≤
      cost μ (fun x => 1+u*(Z c 0 (fun j => A j x)-1)) (fun _ => 1) := by
  dsimp only
  let c := (1-q)/q
  let X := fun x => Z c 0 (fun j => A j x)
  let M := MeasurableSpace.comap (fun x (j : Fin d) => A j x) inferInstance
  let : MeasurableSpace Ω := mΩ
  let f := fun x => 1+u*(X x-1)
  let g := fun x => 1+u*(cap A c d 0 x-1)
  let fp := fun x => max 0 (f x)
  have hhM : M ≤ mΩ := (Measurable.of_eval (fun j : Fin d => hA j)).comap_le
  have hc : 0 ≤ c := div_nonneg (by linarith) hq0.le
  have hrc : ENNReal.ofReal q < 1 := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).2 hq1
  have hXn := positive_visit μ A hA hi hpos (ENNReal.ofReal q) hrc hM hc
  have hXe := (single_visit_mean_one A hA hi hpos q hq0 hq1 hM 0).1
  have hXint : Integrable X μ := hXe
  have hfp : Integrable f μ := (integrable_const _).add ((hXint.sub (integrable_const _)).const_mul _)
  have hclip : fp =ᵐ[μ] f := hXn.mono (fun x hx => max_eq_right (show 0 ≤ f x by
    dsimp [f]
    nlinarith only [hu1,mul_nonneg hu hx]))
  have hfpi : Integrable fp μ := hfp.congr hclip.symm
  have hgn (x) : 0 ≤ g x := by
    dsimp [g]
    nlinarith only [hu1,mul_nonneg hu (cap_nonneg A hpos hc d 0 x)]
  have hXcap := actual_cap_condExp μ A hA hi hpos q hq0 hq1 hM d
  change μ[X | M] =ᵐ[μ] cap A c d 0 at hXcap
  have hfce : μ[f | M] =ᵐ[μ] g := by
    change μ[(1:Ω → ℝ) + u • (X - 1) | M] =ᵐ[μ] g
    have h1 : Integrable (1:Ω → ℝ) μ := integrable_const _
    refine (condExp_add h1 ((hXint.sub h1).const_mul u) _).trans ?_
    have hC1 : μ[(1:Ω → ℝ)|M] = 1 := condExp_const hhM (1:ℝ)
    rw [hC1]
    have hxsub := condExp_sub hXint h1 M
    have hC1 : μ[(1:Ω → ℝ)|M] = 1 := condExp_const hhM (1:ℝ)
    rw [hC1] at hxsub
    filter_upwards [condExp_smul u (X-1) M,hxsub,hXcap] with x hs hx hxc
    change 1 + (μ[u • (X-1) | M]) x = 1+u*(cap A c d 0 x-1)
    change (μ[u • (X-1) | M]) x = u * (μ[X-1 | M]) x at hs
    change (μ[X-1 | M]) x = (μ[X|M]) x-1 at hx
    rw [hs,hx,hxc]
  have hge : (fun x => max 0 (μ[fp|M] x)) =ᵐ[μ] g := by
    filter_upwards [(condExp_congr_ae hclip).trans hfce] with x hx
    rw [hx,max_eq_right (hgn x)]
  change cost μ g (fun _ => 1) ≤ cost μ f (fun _ => 1)
  rw [← cost_congr_left μ hge, ← cost_congr_left μ hclip]
  exact cost_condExp_le μ hhM fp hfpi (fun _ => le_max_left _ _)

end
end RareActualStripCost
