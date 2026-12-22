module

public import ExcursionMobiusTail
public import ExcursionSignedLayerCake
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ExcursionSignedProfile

-- This one proof elaborates nested product and density integrals.
set_option maxHeartbeats 400000 in
theorem profile_transport {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q s : Ω → ℝ) (mq : Measurable q) (ms : Measurable s)
    (hq : ∀ a, 0 ≤ q a) (hs : ∀ a, 0 ≤ s a) {k : ℝ} (hk : 0 < k)
    (hqI : Integrable (fun a => (q a)^k) μ)
    (g f : ℝ → ℝ) (mg : Measurable g)
    (hg0 : ∀ x ≤ 0, g x = 0)
    (hf : ∀ y ≥ 0, f y = ∫ x in Iio y, g x)
    (hgi : Integrable (fun x => |g x| * (if 0 < x then x^(-k) else 0))) :
    (∫ x, g x * (∫ a, x^(-k) * (max (q a-x*s a) 0)^k ∂μ)) =
      k * (∫ y in Ioi (0:ℝ), (∫ a, f (q a*y/(1+s a*y)) ∂μ)*y^(-1-k)) := by
  let ν : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  let p (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (y^(-1-k))
  have mp : Measurable p := (measurable_id.pow_const _).ennreal_ofReal
  let law := μ.prod (ν.withDensity p)
  let : SigmaFinite ν := (inferInstance : SigmaFinite ((volume : Measure ℝ).restrict (Ioi (0:ℝ))))
  let : SigmaFinite (ν.withDensity p) := MeasureTheory.SigmaFinite.withDensity_ofReal (μ := ν)
    (fun y : ℝ => y^(-1-k))
  let : SFinite law := Measure.prod.instSFinite (μ := μ) (ν := ν.withDensity p)
  let V (z : Ω × ℝ) := q z.1 * max z.2 0 / (1+s z.1*max z.2 0)
  have mV : Measurable V := by
    dsimp only [V]
    exact ((mq.comp measurable_fst).mul (measurable_snd.max measurable_const)).div
      (measurable_const.add ((ms.comp measurable_fst).mul (measurable_snd.max measurable_const)))
  have hV (z : Ω × ℝ) : 0 ≤ V z := by
    dsimp only [V]
    exact div_nonneg (mul_nonneg (hq _) (le_max_right _ _))
      (add_nonneg zero_le_one (mul_nonneg (hs _) (le_max_right _ _)))
  let G (x : ℝ) (a : Ω) : ℝ := x^(-k) * (max (q a-x*s a) 0)^k
  have mG (x : ℝ) : Measurable (G x) :=
    (((mq.sub (ms.const_mul x)).max measurable_const).pow_const k).const_mul _
  have hGbound (x : ℝ) (hx : 0 < x) (a : Ω) :
      0 ≤ G x a ∧ G x a ≤ x^(-k) * (q a)^k := by
    have hmax : max (q a-x*s a) 0 ≤ q a := max_le (sub_le_self _ (mul_nonneg hx.le (hs a))) (hq a)
    exact ⟨mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (le_max_right _ _) _),
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ _) hmax hk.le) (Real.rpow_nonneg hx.le _)⟩
  have hG (x : ℝ) (hx : 0 < x) : Integrable (G x) μ := by
    refine (hqI.const_mul (x^(-k))).mono' (mG x).aestronglyMeasurable (ae_of_all _ fun a => ?_)
    rw [Real.norm_of_nonneg (hGbound x hx a).1]
    exact (hGbound x hx a).2
  have htail (x : ℝ) (hx : 0 < x) :
      law {z | x < V z} = ENNReal.ofReal ((∫ a, G x a ∂μ)/k) := by
    rw [Measure.prod_apply (measurableSet_lt measurable_const mV)]
    have hd (a : Ω) : (ν.withDensity p) {y | x < V (a,y)} = ENNReal.ofReal (G x a/k) := by
      have he : MeasurableSet {y | x < V (a,y)} :=
        measurableSet_lt measurable_const (mV.comp (measurable_const.prodMk measurable_id))
      rw [withDensity_apply _ he, ← lintegral_indicator he]
      refine (lintegral_congr_ae ?_).trans (ExcursionMobiusTail.mobius_tail_mass (hs a) hk hx)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      simp [V,p,indicator,max_eq_left (show (0:ℝ) ≤ y from (show (0:ℝ) < y from hy).le)]
    have heq : (fun a => (ν.withDensity p) ((fun b => (a,b)) ⁻¹' {z | x < V z})) =
        (fun a => ENNReal.ofReal (G x a/k)) := funext hd
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal ((hG x hx).div_const k)
      (ae_of_all _ fun a => div_nonneg (hGbound x hx a).1 hk.le), integral_div]
  have hn (x : ℝ) (hx : 0 < x) : 0 ≤ (∫ a, G x a ∂μ) / k :=
    div_nonneg (integral_nonneg (fun a => (hGbound x hx a).1)) hk.le
  have hfin (x : ℝ) (hx : g x ≠ 0) : law {z | x < V z} ≠ ∞ := by
    have hxp : 0 < x := lt_of_not_ge (fun hh => hx (hg0 x hh))
    rw [htail x hxp]
    exact ENNReal.ofReal_ne_top
  have mTail : Measurable (fun x : ℝ => (law {z | x < V z}).toReal) :=
    (measurable_measure_prodMk_left (ν := law) (s := {p : ℝ × (Ω×ℝ) | p.1 < V p.2})
      (measurableSet_lt measurable_fst (mV.comp measurable_snd))).ennreal_toReal
  let K := (∫ a, (q a)^k ∂μ)/k
  have hK : 0 ≤ K := div_nonneg (integral_nonneg fun a => Real.rpow_nonneg (hq a) _) hk.le
  have hint : Integrable (fun x => |g x| * (law {z | x < V z}).toReal) := by
    refine (hgi.const_mul K).mono' ((continuous_abs.measurable.comp mg).mul mTail).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)]
    by_cases hx : 0 < x
    · rw [htail x hx, ENNReal.toReal_ofReal (hn x hx), ite_eq_left hx]
      calc
        _ ≤ |g x| * ((∫ a, x^(-k)*(q a)^k ∂μ)/k) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact div_le_div_of_nonneg_right (integral_mono (hG x hx) (hqI.const_mul _)
            (fun a => (hGbound x hx a).2)) hk.le
        _ = _ := by rw [integral_const_mul]; dsimp [K]; ring
    · rw [hg0 x (le_of_not_gt hx)]
      simp
  obtain ⟨hI,hLC⟩ := weighted_layer_cake law V mV g mg hfin hint
  have hFn : Integrable (fun z => f (V z)) law := hI.congr (ae_of_all _ fun z => (hf _ (hV z)).symm)
  have hinner : (∫ z, f (V z) ∂law) =
      ∫ y, ∫ a, f (V (a,y)) ∂μ ∂(ν.withDensity p) := integral_prod_symm _ hFn
  have hleft : (∫ x, g x * (∫ a, G x a ∂μ)) =
      k * (∫ x, g x*(law {z | x < V z}).toReal) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change g x * (∫ a, G x a ∂μ) = k * (g x * (law {z | x < V z}).toReal)
    by_cases hx : 0 < x
    · rw [htail x hx, ENNReal.toReal_ofReal (hn x hx)]
      field_simp
    · simp [hg0 x (le_of_not_gt hx)]
  change (∫ x, g x*(∫ a, G x a ∂μ)) = _
  rw [hleft, ← hLC, integral_congr_ae (ae_of_all _ fun z => (hf _ (hV z)).symm), hinner]
  congr 1
  rw [integral_withDensity_eq_integral_toReal_smul mp (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hyp : 0 < y := hy
  simp [V,p,max_eq_left hyp.le, ENNReal.toReal_ofReal (Real.rpow_nonneg hyp.le _), smul_eq_mul, mul_comm]

end ExcursionSignedProfile
