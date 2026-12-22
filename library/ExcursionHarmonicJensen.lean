module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Filter Topology
namespace ExcursionHarmonic

theorem square_mean_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Integrable f μ)
    (hsq : Integrable (fun x => (f x)^2) μ) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, (f x)^2 ∂μ := by
  let m := ∫ x, f x ∂μ
  have hnc : 0 ≤ ∫ x, (f x-m)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have he : (fun x => (f x-m)^2) = (fun x => (f x)^2 - (2*m)*f x + m^2) := by
    funext x; ring
  have hsub : Integrable (fun x => (f x)^2-(2*m)*f x) μ := hsq.sub (hf.const_mul (2*m))
  rw [he, integral_add hsub (integrable_const (m^2)),
    integral_sub hsq (hf.const_mul (2*m)), integral_const_mul, integral_const, probReal_univ,
    one_smul] at hnc
  change m^2 ≤ _
  linarith

theorem integrable_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall (by simpa only [Real.norm_eq_abs] using hb))

theorem harmonic_defect_jensen (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ℝ → ℝ) (hh : Measurable h) (C x : ℝ)
    (hC : ∀ y, |h y| ≤ C)
    (hav : ∀ y, (∫ s, h (y+s) ∂ν) = h y) :
    (∫ w, (h (x+w)-h x)^2 ∂μ) ≤
      ∫ z : ℝ × ℝ, (h (x+z.1+z.2)-h (x+z.1))^2 ∂ν.prod μ := by
  let d (w s : ℝ) := h (x+s+w)-h (x+s)
  have hmeas (w : ℝ) : Measurable (d w) := (hh.comp (by fun_prop)).sub (hh.comp (by fun_prop))
  have hbd (w s : ℝ) : |d w s| ≤ 2*C := by
    unfold d
    calc
      _ ≤ |h (x+s+w)| + |h (x+s)| := abs_sub _ _
      _ ≤ _ := by linarith [hC (x+s+w),hC (x+s)]
  have hI (w : ℝ) : Integrable (d w) ν := integrable_bounded ν (hmeas w) (hbd w)
  have h2 (w : ℝ) : Integrable (fun s => (d w s)^2) ν := by
    apply integrable_bounded ν ((hmeas w).pow_const _)
    intro s
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd _ _) _
  have hmean (w : ℝ) : (∫ s, d w s ∂ν) = h (x+w)-h x := by
    have hs : Integrable (fun s => h (x+s+w)) ν :=
      integrable_bounded ν (hh.comp (by fun_prop)) (fun s => hC _)
    have ht : Integrable (fun s => h (x+s)) ν :=
      integrable_bounded ν (hh.comp (by fun_prop)) (fun s => hC _)
    unfold d
    rw [integral_sub hs ht, show (fun s => h (x+s+w)) = (fun s => h (x+w+s)) by
      funext s; congr 1; ring, hav, hav]
  let D : ℝ × ℝ → ℝ := fun z => (d z.2 z.1)^2
  have hD : Integrable D (ν.prod μ) := by
    apply integrable_bounded (ν.prod μ) (show Measurable D by
      exact ((hh.comp (by fun_prop)).sub (hh.comp (by fun_prop))).pow_const _)
    intro z
    change |(d z.2 z.1)^2| ≤ (2*C)^2
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd _ _) _
  change _ ≤ ∫ z, D z ∂ν.prod μ
  rw [← integral_prod_swap (μ := ν) (ν := μ) D]
  change _ ≤ ∫ z, (D ∘ Prod.swap) z ∂μ.prod ν
  rw [integral_prod _ hD.swap]
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall (fun _ => sq_nonneg _)
  · exact hD.swap.integral_prod_left
  · filter_upwards with w
    simpa only [hmean, D, Function.comp_apply, Prod.swap_prod_mk] using square_mean_bound ν (d w) (hI w) (h2 w)

theorem harmonic_translation_ae_of_energy (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (h : ℝ → ℝ) (hh : Measurable h) (C x : ℝ) (hC : ∀ y, |h y| ≤ C)
    (hav : ∀ n y, (∫ s, h (y+s) ∂(ν n)) = h y)
    (b : ℕ → ℝ) (hb : Monotone b) (hB : BddAbove (Set.range b))
    (he : ∀ n, (∫ z : ℝ × ℝ, (h (x+z.1+z.2)-h (x+z.1))^2 ∂(ν n).prod μ) =
      b (n+1)-b n) :
    ∀ᵐ w ∂μ, h (x+w) = h x := by
  let G : ℝ → ℝ := fun w => (h (x+w)-h x)^2
  have hr : ∀ n, (∫ w, G w ∂μ) ≤ b (n+1)-b n := by
    intro n
    rw [← he]
    exact harmonic_defect_jensen μ (ν n) h hh C x hC (hav n)
  have hlim := tendsto_atTop_ciSup hb hB
  have hz : Tendsto (fun n => b (n+1)-b n) atTop (𝓝 0) := by
    simpa only [sub_self,Function.comp_def] using
      (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
  have hInt : Integrable G μ := by
    apply integrable_bounded μ (((hh.comp (by fun_prop)).sub measurable_const).pow_const _)
    intro w
    change |(h (x+w)-h x)^2| ≤ (2*C)^2
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hC (x+w),hC x])) _
  have hg : 0 ≤ᵐ[μ] G := Eventually.of_forall (fun _ => sq_nonneg _)
  have hμ : (∫ w, G w ∂μ) = 0 :=
    le_antisymm (ge_of_tendsto' hz hr) (integral_nonneg_of_ae hg)
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hg hInt).mp hμ
  filter_upwards [h0] with w hw
  change (h (x+w)-h x)^2 = 0 at hw
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hw)

/-- A continuous function which is constant almost everywhere agrees with that
constant at each point having positive measure in every neighborhood. -/
theorem eq_at_neighborhood_positive (μ : Measure ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (c w : ℝ) (ha : ∀ᵐ z ∂μ, f z = c)
    (hs : ∀ U ∈ 𝓝 w, μ U ≠ 0) : f w = c := by
  by_contra hw
  let U : Set ℝ := {z | f z ≠ c}
  have hU : U ∈ 𝓝 w :=
    (isClosed_eq hf continuous_const).isOpen_compl.mem_nhds hw
  exact hs U hU (ae_iff.mp ha)

theorem continuous_constant_of_dense_periods (h : ℝ → ℝ) (hc : Continuous h)
    (S : Set ℝ) (hd : Dense (AddSubgroup.closure S : Set ℝ))
    (hs : ∀ w ∈ S, ∀ x, h (x+w) = h x) :
    ∀ a b, h a = h b := by
  let P : AddSubgroup ℝ :=
    { carrier := {w | ∀ x, h (x+w) = h x}
      zero_mem' := by simp
      add_mem' := by
        intro w z hw hz x
        rw [← add_assoc, hz, hw]
      neg_mem' := by
        intro w hw x
        have hh := hw (x-w)
        rw [sub_add_cancel] at hh
        simpa only [sub_eq_add_neg] using hh.symm }
  have hP : IsClosed (P : Set ℝ) := by
    change IsClosed {w | ∀ x, h (x+w) = h x}
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun x => isClosed_eq (hc.comp (continuous_const.add continuous_id)) continuous_const)
  have hdP : Dense (P : Set ℝ) :=
    hd.mono ((AddSubgroup.closure_le (K := P)).2 hs)
  have hAll : (P : Set ℝ) = Set.univ := by rw [← hP.closure_eq, hdP.closure_eq]
  intro a b
  have hper : (b-a) ∈ P := by
    change b-a ∈ (P : Set ℝ)
    rw [hAll]
    trivial
  have hh := hper a
  rw [show a+(b-a)=b by ring] at hh
  exact hh.symm

theorem bounded_harmonic_constant_of_energy (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (h : ℝ → ℝ) (hc : Continuous h) (C : ℝ) (hC : ∀ y, |h y| ≤ C)
    (hav : ∀ n y, (∫ s, h (y+s) ∂(ν n)) = h y)
    (b : ℝ → ℕ → ℝ) (hb : ∀ x, Monotone (b x)) (hB : ∀ x, BddAbove (Set.range (b x)))
    (he : ∀ x n, (∫ z : ℝ × ℝ, (h (x+z.1+z.2)-h (x+z.1))^2 ∂(ν n).prod μ) =
      b x (n+1)-b x n)
    (S : Set ℝ) (hd : Dense (AddSubgroup.closure S : Set ℝ))
    (hs : ∀ w ∈ S, ∀ U ∈ 𝓝 w, μ U ≠ 0) :
    ∀ a b, h a = h b := by
  apply continuous_constant_of_dense_periods h hc S hd
  intro w hw x
  exact eq_at_neighborhood_positive μ (fun z => h (x+z))
    (hc.comp (continuous_const.add continuous_id)) (h x) w
    (harmonic_translation_ae_of_energy μ ν h hc.measurable C x hC hav
      (b x) (hb x) (hB x) (he x)) (hs w hw)

end ExcursionHarmonic
