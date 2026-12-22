module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace ExcursionForcing

theorem shell_scalar {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) :
    (∫⁻ r in Ico x (x+1), ENNReal.ofReal (r^(k-1)) ∂volume) =
      ENNReal.ofReal (((1+x)^k-x^k)/k) := by
  have hex : -1 < k-1 := by linarith
  have hle : x ≤ x+1 := by linarith
  have hI : IntervalIntegrable (fun r : ℝ => r^(k-1)) volume x (x+1) :=
    intervalIntegral.intervalIntegrable_rpow' hex
  rw [restrict_Ico_eq_restrict_Ioc]
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc x (x+1))]
      (fun r : ℝ => r^(k-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact Real.rpow_nonneg (hx.trans hr.1.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hI.1 hnn, ← intervalIntegral.integral_of_le hle,
    integral_rpow (Or.inl hex)]
  congr 1
  rw [show k-1+1 = k by ring, add_comm x 1]

theorem shell_tonelli {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] (X : Ω → ℝ) (hX : Measurable X)
    (hn : ∀ x, 0 ≤ X x) {k : ℝ} (hk : 0 < k) :
    (∫⁻ r, ENNReal.ofReal (r^(k-1)) * μ {x | X x ≤ r ∧ r < X x+1} ∂volume) =
    ∫⁻ x, ENNReal.ofReal (((1+X x)^k-(X x)^k)/k) ∂μ := by
  let w : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r^(k-1))
  have hpow : Measurable (fun r : ℝ => r^(k-1)) :=
    measurable_of_continuousOn_compl_singleton 0 (fun r (hr : r ≠ 0) =>
      (Real.continuousAt_rpow_const r (k-1) (Or.inl hr)).continuousWithinAt)
  have hw : Measurable w := hpow.ennreal_ofReal
  let F : ℝ → Ω → ℝ≥0∞ := fun r x => if X x ≤ r ∧ r < X x+1 then w r else 0
  have hD : MeasurableSet {z : ℝ × Ω | X z.2 ≤ z.1 ∧ z.1 < X z.2+1} :=
    (measurableSet_le (hX.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst ((hX.comp measurable_snd).add measurable_const))
  have hF : Measurable (Function.uncurry F) := by
    convert (hw.comp measurable_fst).indicator hD using 1
    funext z
    rcases z with ⟨r,x⟩
    simp [Function.uncurry, F, Set.indicator]
  have hrow (r : ℝ) : (∫⁻ x, F r x ∂μ) = w r * μ {x | X x ≤ r ∧ r < X x+1} := by
    have he : F r = ({x | X x ≤ r ∧ r < X x+1} : Set Ω).indicator (fun _ => w r) := by
      funext x
      simp [F, Set.indicator]
    have hm : MeasurableSet {x | X x ≤ r ∧ r < X x+1} :=
      (measurableSet_le hX measurable_const).inter (measurableSet_lt measurable_const (hX.add measurable_const))
    rw [he, lintegral_indicator hm, setLIntegral_const]
  have hcol (x : Ω) : (∫⁻ r, F r x ∂volume) =
      ENNReal.ofReal (((1+X x)^k-(X x)^k)/k) := by
    have he : (fun r => F r x) = (Ico (X x) (X x+1)).indicator w := by
      funext r
      simp [F, Set.indicator, mem_Ico]
    rw [he, lintegral_indicator measurableSet_Ico]
    exact shell_scalar hk (hn x)
  simpa only [hrow, hcol] using (lintegral_lintegral_swap (μ := volume) (ν := μ) hF.aemeasurable)

theorem forcing_integral_mass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] (X : Ω → ℝ) (hX : Measurable X)
    (hn : ∀ x, 0 ≤ X x) {k : ℝ} (hk : 0 < k)
    (hΔ : Integrable (fun x => (1+X x)^k-(X x)^k) μ) :
    (∫⁻ r, ENNReal.ofReal (r^(k-1)) * μ {x | X x ≤ r ∧ r < X x+1} ∂volume) =
    ENNReal.ofReal ((∫ x, ((1+X x)^k-(X x)^k) ∂μ) / k) := by
  rw [shell_tonelli μ X hX hn hk]
  have hnn : ∀ x, 0 ≤ ((1+X x)^k-(X x)^k)/k := by
    intro x
    exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hn x) (by linarith) hk.le)) hk.le
  have hI : Integrable (fun x => ((1+X x)^k-(X x)^k)/k) μ := hΔ.div_const k
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hnn), integral_div]

theorem forcing_integral_mass_log {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] (X : Ω → ℝ) (hX : Measurable X)
    (hn : ∀ x, 0 ≤ X x) {k : ℝ} (hk : 0 < k)
    (hΔ : Integrable (fun x => (1+X x)^k-(X x)^k) μ) :
    (∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (k*z)) *
        μ {x | X x ≤ Real.exp z ∧ Real.exp z < X x+1} ∂volume) =
    ENNReal.ofReal ((∫ x, ((1+X x)^k-(X x)^k) ∂μ) / k) := by
  let g : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r^(k-1)) * μ {x | X x ≤ r ∧ r < X x+1}
  have hneg : (∫⁻ r in Iio (0:ℝ), g r ∂volume) = 0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iio] with r hr
    have he : {x | X x ≤ r ∧ r < X x+1} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun x hx => (not_lt_of_ge ((hn x).trans hx.1)) hr)
    simp [g,he]
  have hcut : (∫⁻ r in Ioi (0:ℝ), g r ∂volume) = ∫⁻ r, g r ∂volume := by
    rw [restrict_Ioi_eq_restrict_Ici, ← lintegral_add_compl (μ := volume) g (measurableSet_Ici (a := (0:ℝ))), compl_Ici, hneg, add_zero]
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul (f := Real.exp) (f' := Real.exp)
    (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)) (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
    Real.exp_injective.injOn g
  rw [image_univ, Real.range_exp, Measure.restrict_univ, hcut] at hsub
  rw [← forcing_integral_mass μ X hX hn hk hΔ, hsub]
  apply lintegral_congr
  intro z
  simp only [g, abs_of_pos (Real.exp_pos z), ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_mul (Real.exp_pos z).le, ← Real.exp_mul, ← Real.exp_add]
  congr 2
  ring

end ExcursionForcing
