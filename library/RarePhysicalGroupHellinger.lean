module

public import RarePhysicalGroupError
public import RareStripHellinger

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators
namespace RareGroupLikelihood
open RareGroupEnvelope RareActualCappedVisit

theorem hellinger_eLp {W : Type*} [MeasurableSpace W] (M : Measure W)
    (u v : W → ℝ) (mu : Measurable u) (mv : Measurable v)
    (hu : ∀ w, 0 ≤ u w) (hv : ∀ w, 1/2 ≤ v w)
    {b : ℝ≥0∞} (hb : 1≤b) (hbf : b≠∞) (hb2 : b.toReal ≤ 2) {A : ℝ}
    (hA : eLpNorm (u-v) b M ≤ ENNReal.ofReal A) :
    (∫⁻ w, ENNReal.ofReal (RareStripHellinger.sqH (u w) (v w)) ∂M) ≤
      2*(ENNReal.ofReal A)^b.toReal := by
  have hbr : 1≤b.toReal := by simpa using ENNReal.toReal_mono hbf hb
  have hbpos : 0<b.toReal := by linarith
  have hbn : b≠0 := ne_of_gt (zero_lt_one.trans_le hb)
  have H := ENNReal.rpow_le_rpow hA hbpos.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hbn hbf (mu.sub mv).aestronglyMeasurable,
    ← ENNReal.rpow_mul, one_div_mul_cancel hbpos.ne',ENNReal.rpow_one] at H
  calc
    _ ≤ ∫⁻ w, 2*‖(u-v) w‖ₑ^b.toReal ∂M := lintegral_mono fun w => by
      refine (ENNReal.ofReal_le_ofReal (RareStripHellinger.linearization_power
        (hu w) (hv w) hbr hb2)).trans_eq ?_
      simp only [Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hbpos.le]
      norm_num
    _ = 2*(∫⁻ w, ‖(u-v) w‖ₑ^b.toReal ∂M) :=
      lintegral_const_mul _ ((mu.sub mv).eNorm.pow_const _)
    _ ≤ _ := mul_le_mul_of_nonneg_left H (by positivity)

theorem physical_group_hellinger_error {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (mr : Measurable r)
    (hr : ∀ y, 0 ≤ r y) {a q R : ℝ} (ha : 0≤a) (ha1 : a≤1)
    (hq : 0<q) (hq1 : q<1) (hR : 0≤R) (hqr : q*R<1)
    {b : ℝ≥0∞} (hb : 1≤b) (hbf : b≠∞) (hb2 : b.toReal ≤ 2)
    (hrn : eLpNorm r b μ ≤ ENNReal.ofReal R)
    (n d : ℕ) (G : Finset ℕ) (hG : G ⊆ Finset.range n)
    (hfit : ∀ j∈G, j+(d+1) ≤ n) (y₀ : Y)
    (hsmall : (G.card : ℝ)*(a*(R+((1-q)*R)/(1-q*R))) ≤ 1/2)
    (haG : (G.card : ℝ)*a ≤ 1/2) :
    let K := R+((1-q)*R)/(1-q*R)
    let p := canonicalWeight q d
    let len := fun l : Fin (d+1) => (l:ℕ)+1
    (∫⁻ y : Fin n → Y, ENNReal.ofReal (RareStripHellinger.sqH
      (∑ S ∈ G.powerset, component p len r a G S (extendWord y₀ n y))
      (1+∑ i ∈ G, a*(single p len r i (extendWord y₀ n y)-1)))
      ∂(Measure.pi (fun _ : Fin n => μ))) ≤
      2*(ENNReal.ofReal ((1/2+K+2*K^2)*((G.card:ℝ)*a)^2))^b.toReal := by
  classical
  dsimp only
  let p := canonicalWeight q d
  let len := fun l : Fin (d+1) => (l:ℕ)+1
  let u (y : Fin n → Y) := ∑ S ∈ G.powerset, component p len r a G S (extendWord y₀ n y)
  let v (y : Fin n → Y) := 1+∑ i ∈ G, a*(single p len r i (extendWord y₀ n y)-1)
  have hp : ∀ l, 0 ≤ p l := canonicalWeight_nonneg hq.le hq1.le d
  have mExt : Measurable (extendWord y₀ n) := Measurable.of_eval fun k => by
    by_cases hk : k<n
    · simpa [extendWord,hk] using (measurable_pi_apply (⟨k,hk⟩ : Fin n) :
        Measurable (fun y : Fin n → Y => y ⟨k,hk⟩))
    · simp [extendWord,hk,measurable_const]
  have mu : Measurable u :=
    Finset.measurable_sum _ fun S _ =>
      (RareGroupComponentLp.measurable_component p len r mr a G S).comp mExt
  have ms (i : ℕ) : Measurable (single p len r i) := by
    unfold single
    exact Finset.measurable_sum _ fun l _ => measurable_const.mul
      (RareGroupComponentLp.measurable_visit r mr i (len l))
  have mv : Measurable v := measurable_const.add (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (((ms i).comp mExt).sub measurable_const))
  have hu (y : Fin n → Y) : 0 ≤ u y :=
    Finset.sum_nonneg fun S hS =>
      (component_le p hp len r hr ha ha1 G S n
        ((Finset.mem_powerset.mp hS).trans hG) (extendWord y₀ n y)).1
  have hv (y : Fin n → Y) : 1/2 ≤ v y := by
    have hh : -(G.card : ℝ)*a ≤
        ∑ i ∈ G, a*(single p len r i (extendWord y₀ n y)-1) := by
      calc
        _ = ∑ _i ∈ G, -a := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i _ => by
          have := mul_nonneg ha (single_nonneg p hp len r hr i (extendWord y₀ n y))
          linarith)
    dsimp [v]
    linarith
  exact hellinger_eLp (Measure.pi (fun _ : Fin n => μ)) u v mu mv hu hv hb hbf hb2
    (physical_group_density_error μ r mr hr ha ha1 hq hq1 hR hqr hb hbf hrn n d G hG hfit y₀ hsmall)
end RareGroupLikelihood
