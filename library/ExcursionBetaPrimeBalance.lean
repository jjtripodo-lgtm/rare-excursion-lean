module

public import ExcursionBetaPrimeExample

@[expose] public section

open Set MeasureTheory
namespace ExcursionBetaPrimeExample
noncomputable section

def stationaryWeight (b k t y : ℝ) :=
  y^(b-1)*(t+y)^(-(b+k))*(1+y)^(-b)

def transitionDensity (b k t y x : ℝ) :=
  x^(b-1)*(t+y)^(b+k)*(1+y)^b /
    (((Real.Gamma b*Real.Gamma (b+k))/Real.Gamma (b+(b+k))) *
      (t+x+y+x*y)^(2*b+k))

theorem detailed_balance_density {b k t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    stationaryWeight b k t y * transitionDensity b k t y x =
      stationaryWeight b k t x * transitionDensity b k t x y := by
  have h1x := (Real.rpow_pos_of_pos (show 0 < t+x by positivity) (b+k)).ne'
  have h2x := (Real.rpow_pos_of_pos (show 0 < 1+x by positivity) b).ne'
  have h1y := (Real.rpow_pos_of_pos (show 0 < t+y by positivity) (b+k)).ne'
  have h2y := (Real.rpow_pos_of_pos (show 0 < 1+y by positivity) b).ne'
  have huv : t+x+y+x*y = t+y+x+y*x := by ring
  unfold stationaryWeight transitionDensity
  rw [huv, Real.rpow_neg (show 0 ≤ t+y by positivity),
    Real.rpow_neg (show 0 ≤ t+x by positivity),
    Real.rpow_neg (show 0 ≤ 1+y by positivity),
    Real.rpow_neg (show 0 ≤ 1+x by positivity)]
  simp only [div_eq_mul_inv]
  calc
    _ = y^(b-1)*x^(b-1)*
        (((Real.Gamma b*Real.Gamma (b+k))/Real.Gamma (b+(b+k))) *
          (t+y+x+y*x)^(2*b+k))⁻¹ := by
        field_simp [h1y,h2y]
    _ = _ := by
      field_simp [h1x,h2x]

theorem stationary_weight_integrable {b k t : ℝ}
    (hb : 0 < b) (hk : 0 < k) (ht : 0 < t) (ht1 : t ≤ 1) :
    IntegrableOn (stationaryWeight b k t) (Ioi 0) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have hi : Integrable (fun y => t^(-(b+k)) * kernel b (b+k) y) μ :=
    (halfline_beta hb (add_pos hb hk)).1.const_mul _
  have meas : Measurable (stationaryWeight b k t) := by
    unfold stationaryWeight
    fun_prop
  change Integrable (stationaryWeight b k t) μ
  apply hi.mono' meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
  have hy' : 0 < y := hy
  have h1 : 0 < 1+y := by positivity
  have hs : 0 < t*(1+y) := mul_pos ht h1
  have hty : t*(1+y) ≤ t+y := by nlinarith
  have hb' : -(b+k) ≤ 0 := by linarith
  have hpow : (t+y)^(-(b+k)) ≤ (t*(1+y))^(-(b+k)) :=
    Real.rpow_le_rpow_of_nonpos hs hty hb'
  rw [Real.mul_rpow ht.le h1.le] at hpow
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold stationaryWeight; positivity)]
  unfold stationaryWeight kernel
  calc
    _ ≤ y^(b-1)*(t^(-(b+k))*(1+y)^(-(b+k)))*(1+y)^(-b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ = t^(-(b+k))*(y^(b-1) * ((1+y)^(-(b+k))*(1+y)^(-b))) := by ring
    _ = _ := by rw [← Real.rpow_add h1]; congr 3; ring

theorem stationary_weight_integral_pos {b k t : ℝ}
    (hb : 0 < b) (hk : 0 < k) (ht : 0 < t) (ht1 : t ≤ 1) :
    0 < ∫ y in Ioi (0:ℝ), stationaryWeight b k t y := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have hi : Integrable (stationaryWeight b k t) μ :=
    stationary_weight_integrable hb hk ht ht1
  have hp (y : ℝ) (hy : 0 < y) : 0 < stationaryWeight b k t y := by
    unfold stationaryWeight
    positivity
  have hn : 0 ≤ᵐ[μ] stationaryWeight b k t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    exact (hp y hy).le
  change 0 < ∫ y, stationaryWeight b k t y ∂μ
  rw [integral_pos_iff_support_of_nonneg_ae hn hi]
  have hsub : Ioc (1:ℝ) 2 ⊆ Function.support (stationaryWeight b k t) := fun y hy =>
    Function.mem_support.2 (hp y (zero_lt_one.trans hy.1)).ne'
  have hμ : μ (Ioc (1:ℝ) 2) = 1 := by
    unfold μ
    have hs : Ioc (1:ℝ) 2 ⊆ Ioi 0 := fun _ h => zero_lt_one.trans h.1
    rw [Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr hs, Real.volume_Ioc]
    norm_num
  exact lt_of_lt_of_le (by rw [hμ]; exact zero_lt_one) (measure_mono hsub)

end
end ExcursionBetaPrimeExample
