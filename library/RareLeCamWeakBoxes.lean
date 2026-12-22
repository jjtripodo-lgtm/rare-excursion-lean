module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
namespace RareLeCamQuantization

private def ramp (M z : ℝ) : ℝ := max 0 (min 1 (M*z))

private theorem ramp_lower (M z : ℝ) (hM : 0 ≤ M) :
    ramp M z ≤ ({z : ℝ | 0 < z}).indicator (fun _ => (1 : ℝ)) z := by
  by_cases h : 0 < z
  · rw [Set.indicator_of_mem h]
    exact max_le zero_le_one (min_le_left _ _)
  · rw [Set.indicator_of_notMem h]
    exact max_le le_rfl ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos hM (le_of_not_gt h)))

private theorem clip_lower_limit {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (h : X → ℝ) (hc : Continuous h) :
    Tendsto (fun M : ℝ => ∫ x, ramp M (h x) ∂μ) atTop (𝓝 (μ.real {x | 0 < h x})) := by
  have hset : MeasurableSet {x | 0 < h x} := measurableSet_lt measurable_const hc.measurable
  rw [← mul_one (μ.real _), ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hset]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact .of_forall fun _ =>
      ((continuous_const.max (continuous_const.min (continuous_const.mul hc))).measurable).aestronglyMeasurable
  · refine .of_forall fun M => ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · exact integrable_const _
  · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    by_cases hx : 0 < h x
    · filter_upwards [eventually_ge_atTop ((h x)⁻¹)] with M hM
      rw [Set.indicator_of_mem hx]
      symm
      have hm : 1 ≤ M * h x := by
        calc
          1 = (h x)⁻¹ * h x := (inv_mul_cancel₀ hx.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hM hx.le
      simp [ramp, min_eq_left hm]
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with M hM
      rw [Set.indicator_of_notMem hx]
      exact le_antisymm (le_max_left _ _) (ramp_lower M (h x) hM |>.trans_eq
        (Set.indicator_of_notMem hx _))

/-- Portmanteau for box margins from the defining bounded-test convergence.
The event may contain any part of its limit-null zero margin. -/
theorem tendsto_counts_of_continuous_margin {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (h : X → ℝ) (hc : Continuous h) (A : Set X) (hA : MeasurableSet A)
    (hpos : {x | 0 < h x} ⊆ A) (hneg : {x | h x < 0} ⊆ Aᶜ)
    (hzero : ν {x | h x = 0} = 0)
    (hweak : ∀ g : X → ℝ, Continuous g → (∃ B : ℝ, ∀ x, |g x| ≤ B) →
      Tendsto (fun n => ∫ x, g x ∂(μ n)) atTop (𝓝 (∫ x, g x ∂ν))) :
    Tendsto (fun n => (μ n).real A) atTop (𝓝 (ν.real A)) := by
  have low (k : X → ℝ) (hk : Continuous k) (B : Set X) (hB : MeasurableSet B)
      (hsub : {x | 0 < k x} ⊆ B) (b : ℝ) (hb : b < ν.real {x | 0 < k x}) :
      ∀ᶠ n in atTop, b < (μ n).real B := by
    have hc := clip_lower_limit ν k hk
    obtain ⟨M, hM0, hbM⟩ := ((eventually_ge_atTop (0:ℝ)).and
      ((tendsto_order.1 hc).1 b hb)).exists
    let g := fun x => ramp M (k x)
    have hg : Continuous g := continuous_const.max
      (continuous_const.min (continuous_const.mul hk))
    have hgBound (x : X) : |g x| ≤ 1 := by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
    have he := (tendsto_order.1 (hweak g hg ⟨1,hgBound⟩)).1 b hbM
    filter_upwards [he] with n hn
    refine hn.trans_le ?_
    rw [← mul_one ((μ n).real B), ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hB]
    have hi : Integrable g (μ n) := Integrable.of_bound hg.aestronglyMeasurable 1
      (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hgBound x)
    apply integral_mono hi ((integrable_const _).indicator hB)
    intro x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      exact max_le zero_le_one (min_le_left _ _)
    · rw [Set.indicator_of_notMem hx]
      have hkx : ¬ 0 < k x := fun p => hx (hsub p)
      exact (ramp_lower M (k x) hM0).trans_eq (Set.indicator_of_notMem hkx _)
  have hae : ∀ᵐ x ∂ν, h x ≠ 0 := ae_iff.2 (by simpa only [not_not] using hzero)
  have hEqP : ν.real A = ν.real {x | 0 < h x} := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hae] with x hx
    constructor
    · intro hxa
      exact lt_of_le_of_ne (le_of_not_gt (fun hn => (hneg hn) hxa)) (Ne.symm hx)
    · exact fun hp => hpos (show x ∈ {x | 0 < h x} from hp)
  have hEqN : ν.real Aᶜ = ν.real {x | 0 < -h x} := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hae] with x hx
    constructor
    · intro hxa
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (fun hp => hxa (hpos hp))) hx)
    · exact fun hn => hneg (neg_pos.mp hn)
  apply tendsto_order.2
  constructor
  · intro b hb
    exact low h hc A hA hpos b (hEqP ▸ hb)
  · intro b hb
    have he (m : Measure X) [IsProbabilityMeasure m] : m.real Aᶜ = 1 - m.real A := by
      rw [measureReal_compl hA, Measure.real, measure_univ, ENNReal.toReal_one]
    have hb' : 1-b < ν.real {x | 0 < -h x} := by rw [← hEqN, he ν]; linarith
    have hp := low (fun x => -h x) hc.neg Aᶜ hA.compl
      (fun x hx => by
        apply hneg
        change 0 < -h x at hx
        change h x < 0
        exact neg_pos.mp hx) (1-b) hb'
    filter_upwards [hp] with n hn
    rw [he (μ n)] at hn
    linarith
private def listMargin {X : Type*} (l : List (X → ℝ)) (x : X) : ℝ :=
  l.foldr (fun h r => min (h x) r) 1

private theorem listMargin_continuous {X : Type*} [TopologicalSpace X]
    (l : List (X → ℝ)) (hc : ∀ h ∈ l, Continuous h) : Continuous (listMargin l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    change Continuous (fun x => min (a x) (listMargin l x))
    exact (hc a (List.mem_cons_self ..)).min (ih fun b hb => hc b (List.mem_cons_of_mem a hb))

private theorem listMargin_pos {X : Type*} (l : List (X → ℝ)) (x : X) :
    0 < listMargin l x ↔ ∀ h ∈ l, 0 < h x := by
  induction l with
  | nil => simp [listMargin]
  | cons a l ih =>
    change (0 < min (a x) (listMargin l x)) ↔ _
    simp [lt_min_iff, ih]

private theorem listMargin_nonneg {X : Type*} (l : List (X → ℝ)) (x : X) :
    0 ≤ listMargin l x ↔ ∀ h ∈ l, 0 ≤ h x := by
  induction l with
  | nil => simp [listMargin]
  | cons a l ih =>
    change (0 ≤ min (a x) (listMargin l x)) ↔ _
    simp [le_min_iff, ih]

private theorem listMargin_ne {X : Type*} (l : List (X → ℝ)) (x : X)
    (h : ∀ v ∈ l, v x ≠ 0) : listMargin l x ≠ 0 := by
  induction l with
  | nil => simp [listMargin]
  | cons a l ih =>
    change min (a x) (listMargin l x) ≠ 0
    exact min_rec' (p := fun z : ℝ => z ≠ 0)
      (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- Closed, open, and any half-open version of a finite box converge under
weak null-law convergence when each of its facet hyperplanes is limit-null. -/
theorem tendsto_counts_of_finite_facets {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (l : List (X → ℝ)) (hc : ∀ h ∈ l, Continuous h)
    (A : Set X) (hA : MeasurableSet A)
    (hpos : ∀ x, (∀ h ∈ l, 0 < h x) → x ∈ A)
    (hneg : ∀ x ∈ A, ∀ h ∈ l, 0 ≤ h x)
    (hzero : ∀ h ∈ l, ν {x | h x = 0} = 0)
    (hweak : ∀ g : X → ℝ, Continuous g → (∃ B : ℝ, ∀ x, |g x| ≤ B) →
      Tendsto (fun n => ∫ x, g x ∂(μ n)) atTop (𝓝 (∫ x, g x ∂ν))) :
    Tendsto (fun n => (μ n).real A) atTop (𝓝 (ν.real A)) := by
  have hae (l : List (X → ℝ)) (hz : ∀ h ∈ l, ν {x | h x = 0} = 0) :
      ∀ᵐ x ∂ν, ∀ h ∈ l, h x ≠ 0 := by
    induction l with
    | nil => exact ae_of_all _ (by simp)
    | cons a l ih =>
      have ha : ∀ᵐ x ∂ν, a x ≠ 0 := ae_iff.2
        (by simpa only [not_not] using hz a (List.mem_cons_self ..))
      filter_upwards [ha, ih (fun h hh => hz h (List.mem_cons_of_mem a hh))] with x h1 h2
      intro h hh
      rcases List.mem_cons.1 hh with rfl | hh
      · exact h1
      · exact h2 h hh
  apply tendsto_counts_of_continuous_margin μ ν (listMargin l) (listMargin_continuous l hc) A hA
  · intro x hx
    exact hpos x ((listMargin_pos l x).1 hx)
  · intro x hx ha
    exact not_lt_of_ge ((listMargin_nonneg l x).2 (hneg x ha)) hx
  · have H : ∀ᵐ x ∂ν, listMargin l x ≠ 0 := (hae l hzero).mono (listMargin_ne l)
    simpa only [not_not] using ae_iff.1 H
  · exact hweak
/-- Convert weak null-law convergence of observation vectors to convergence of
their unweighted raw-record bin counts, even with varying sample spaces. -/
theorem tendsto_pullback_counts_of_finite_facets
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ξ X : Type*} [MeasurableSpace Ξ] [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (u : ∀ n, Ω n → X) (v : Ξ → X) (hu : ∀ n, Measurable (u n)) (hv : Measurable v)
    (l : List (X → ℝ)) (hc : ∀ h ∈ l, Continuous h)
    (A : Set X) (hA : MeasurableSet A)
    (hpos : ∀ x, (∀ h ∈ l, 0 < h x) → x ∈ A)
    (hneg : ∀ x ∈ A, ∀ h ∈ l, 0 ≤ h x)
    (hzero : ∀ h ∈ l, ν {x | h (v x) = 0} = 0)
    (hweak : ∀ g : X → ℝ, Continuous g → (∃ B : ℝ, ∀ x, |g x| ≤ B) →
      Tendsto (fun n => ∫ x, g (u n x) ∂(μ n)) atTop (𝓝 (∫ x, g (v x) ∂ν))) :
    Tendsto (fun n => (μ n).real ((u n) ⁻¹' A)) atTop (𝓝 (ν.real (v ⁻¹' A))) := by
  let μv := fun n => Measure.map (u n) (μ n)
  let νv := Measure.map v ν
  let _ : ∀ n, IsProbabilityMeasure (μv n) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hu n).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure νv :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).2 inferInstance
  have H := tendsto_counts_of_finite_facets μv νv l hc A hA hpos hneg (fun h hh => by
    change Measure.map v ν {x | h x = 0} = 0
    rw [Measure.map_apply hv (measurableSet_eq_fun (hc h hh).measurable measurable_const)]
    exact hzero h hh) (fun g hg hB => by
      have h₁ (n : ℕ) : (∫ x, g x ∂(μv n)) = ∫ x, g (u n x) ∂(μ n) :=
        integral_map (hu n).aemeasurable hg.measurable.aestronglyMeasurable
      have h₂ : (∫ x, g x ∂νv) = ∫ x, g (v x) ∂ν :=
        integral_map hv.aemeasurable hg.measurable.aestronglyMeasurable
      simpa only [h₁,h₂] using hweak g hg hB)
  have h₁ (n : ℕ) : (μv n).real A = (μ n).real (u n ⁻¹' A) := by
    simp only [μv, Measure.real, Measure.map_apply (hu n) hA]
  have h₂ : νv.real A = ν.real (v ⁻¹' A) := by simp only [νv, Measure.real, Measure.map_apply hv hA]
  simpa only [h₁,h₂] using H
end RareLeCamQuantization
