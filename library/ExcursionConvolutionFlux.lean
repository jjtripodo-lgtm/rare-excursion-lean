module

public import ExcursionTiltedLogJoin
public import ExcursionFluxPotential

@[expose] public section

open MeasureTheory Set Topology Filter
open scoped ENNReal
namespace ExcursionConvolutionFlux
open ExcursionHarmonicEnergy ExcursionRenewalEquation

noncomputable section

def up (F : Measure ℝ) (b x : ℝ) : ℝ≥0∞ :=
  if x ≤ b then F (Ioi (b-x)) else 0

def down (F : Measure ℝ) (b x : ℝ) : ℝ≥0∞ :=
  if b < x then F (Iic (b-x)) else 0

theorem crossing_sections (G F : Measure ℝ) [IsProbabilityMeasure F]
    (b : ℝ) :
    (∫⁻ x, up F b x ∂G) = (G.prod F) {q | q.1 ≤ b ∧ b < q.1+q.2} ∧
    (∫⁻ x, down F b x ∂G) = (G.prod F) {q | b < q.1 ∧ q.1+q.2 ≤ b} := by
  have hu : MeasurableSet {q : ℝ × ℝ | q.1 ≤ b ∧ b < q.1+q.2} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
  have hd : MeasurableSet {q : ℝ × ℝ | b < q.1 ∧ q.1+q.2 ≤ b} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
  constructor
  · rw [Measure.prod_apply hu]
    apply lintegral_congr
    intro x
    unfold up
    by_cases h : x ≤ b
    · rw [ite_eq_left h]; congr 1; ext y
      change b-x < y ↔ x ≤ b ∧ b < x+y
      constructor
      · intro hy; exact ⟨h, by linarith⟩
      · intro hy; linarith [hy.2]
    · rw [ite_eq_right h]
      have he : (Prod.mk x) ⁻¹' {q : ℝ × ℝ | q.1 ≤ b ∧ b < q.1+q.2} = ∅ := by
        ext y; simp [h]
      rw [he, measure_empty]
  · rw [Measure.prod_apply hd]
    apply lintegral_congr
    intro x
    unfold down
    by_cases h : b < x
    · rw [ite_eq_left h]; congr 1; ext y
      change y ≤ b-x ↔ b < x ∧ x+y ≤ b
      constructor
      · intro hy; exact ⟨h, by linarith⟩
      · intro hy; linarith [hy.2]
    · rw [ite_eq_right h]
      have he : (Prod.mk x) ⁻¹' {q : ℝ × ℝ | b < q.1 ∧ q.1+q.2 ≤ b} = ∅ := by
        ext y; simp [h]
      rw [he, measure_empty]

theorem one_step (G F : Measure ℝ) [IsProbabilityMeasure F] (b : ℝ) :
    (∫⁻ x, up F b x ∂G) + (G.conv F) (Iic b) =
      G (Iic b) + ∫⁻ x, down F b x ∂G := by
  let L : Set (ℝ × ℝ) := {q | q.1 ≤ b}
  let R : Set (ℝ × ℝ) := {q | q.1+q.2 ≤ b}
  have hL : MeasurableSet L := measurableSet_le measurable_fst measurable_const
  have hR : MeasurableSet R := measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hp := crossing_sections G F b
  have h1 : {q : ℝ × ℝ | q.1 ≤ b ∧ b < q.1+q.2} = L \ R := by
    ext q; simp [L,R,not_le]
  have h2 : {q : ℝ × ℝ | b < q.1 ∧ q.1+q.2 ≤ b} = R \ L := by
    ext q; simp [L,R,not_le,and_comm]
  have h3 : (G.prod F) L = G (Iic b) := by
    rw [show L = Iic b ×ˢ (univ : Set ℝ) by ext q; simp [L]]
    rw [Measure.prod_prod, measure_univ, mul_one]
  have h4 : (G.prod F) R = (G.conv F) (Iic b) := by
    rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Iic]
    rfl
  rw [hp.1, hp.2, h1, h2, ← h3, ← h4]
  have hl := measure_inter_add_sdiff (μ := G.prod F) L hR
  have hr := measure_inter_add_sdiff (μ := G.prod F) R hL
  rw [inter_comm R L] at hr
  rw [← hl, ← hr]
  ac_rfl

theorem one_step_bounds (G F : Measure ℝ) [IsProbabilityMeasure F] (b : ℝ) :
    (∫⁻ x, up F b x ∂G) ≤ G (Iic b) ∧
    (∫⁻ x, down F b x ∂G) ≤ (G.conv F) (Iic b) := by
  rw [(crossing_sections G F b).1, (crossing_sections G F b).2]
  constructor
  · rw [← mul_one (G (Iic b)), ← measure_univ (μ := F), ← Measure.prod_prod]
    exact measure_mono (fun q h => ⟨h.1, mem_univ _⟩)
  · rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Iic]
    exact measure_mono (fun _ h => h.2)

theorem exponential_left (G : Measure ℝ) {θ : ℝ} (ht : 0 < θ) (b : ℝ) :
    G (Iic b) ≤ ENNReal.ofReal (Real.exp (θ*b)) *
      ∫⁻ x, ENNReal.ofReal (Real.exp (-θ*x)) ∂G := by
  calc
    _ = ∫⁻ x, (Iic b).indicator 1 x ∂G := (lintegral_indicator_one measurableSet_Iic).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (θ*b)) * ENNReal.ofReal (Real.exp (-θ*x)) ∂G := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ Iic b
      · change (Iic b).indicator 1 x ≤ ENNReal.ofReal (Real.exp (θ*b)) * ENNReal.ofReal (Real.exp (-θ*x))
        rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.exp_zero, Real.exp_le_exp]
        have h := mul_nonneg ht.le (sub_nonneg.mpr (mem_Iic.1 hx))
        nlinarith only [h]
      · rw [indicator_of_notMem hx]
        exact bot_le
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

def U (F : Measure ℝ) : Measure ℝ := Measure.sum (convolutionPowers F)

theorem flux (F : Measure ℝ) [IsProbabilityMeasure F] {θ : ℝ}
    (hθ : 0 < θ)
    (hsmall : (∫⁻ x, ENNReal.ofReal (Real.exp (-θ*x)) ∂F) < 1) (b : ℝ) :
    (∫⁻ x, up F b x ∂U F) ≠ ∞ ∧ (∫⁻ x, down F b x ∂U F) ≠ ∞ ∧
    (∫⁻ x, up F b x ∂U F) = (if 0 ≤ b then 1 else 0) + (∫⁻ x, down F b x ∂U F) := by
  let m := ∫⁻ x, ENNReal.ofReal (Real.exp (-θ*x)) ∂F
  let C := ENNReal.ofReal (Real.exp (θ*b))
  let h := fun n => (convolutionPowers F n) (Iic b)
  let a := fun n => ∫⁻ x, up F b x ∂convolutionPowers F n
  let d := fun n => ∫⁻ x, down F b x ∂convolutionPowers F n
  have hb (n : ℕ) : h n ≤ C*m^n := by
    have hz := exponential_left (convolutionPowers F n) hθ b
    rw [convolution_exp F (-θ) n] at hz
    exact hz
  have ha (n : ℕ) : a n ≤ C*m^n :=
    ((one_step_bounds (convolutionPowers F n) F b).1).trans (hb n)
  have hd (n : ℕ) : d n ≤ C*m^(n+1) :=
    ((one_step_bounds (convolutionPowers F n) F b).2).trans (hb (n+1))
  have ht : (∑' n : ℕ, C*m^n) ≠ ∞ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hsmall)))
  have hta : (∑' n, a n) ≠ ∞ := ne_top_of_le_ne_top ht (tsum_le_tsum ha)
  have htd : (∑' n, d n) ≠ ∞ := by
    apply ne_top_of_le_ne_top ht
    apply tsum_le_tsum
    intro n
    have hn := hd n
    rw [pow_succ] at hn
    exact hn.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hsmall.le |>.trans_eq (mul_one _)))
  have h0 : h 0 = if 0 ≤ b then 1 else 0 := by
    change Measure.dirac 0 (Iic b) = _
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    simp [indicator, mem_Iic]
  have hstep (n : ℕ) : a n + h (n+1) = h n + d n := one_step _ F b
  have htel (n : ℕ) : (∑ j ∈ Finset.range n, a j) + h n =
      h 0 + ∑ j ∈ Finset.range n, d j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, hstep n,
        ← add_assoc, ih, add_assoc]
  have hz : Tendsto h atTop (𝓝 0) := by
    have ht' := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hsmall)
      (Or.inr (a := (0:ℝ≥0∞) ≠ 0) (show C ≠ ∞ from ENNReal.ofReal_ne_top))
    rw [mul_zero] at ht'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' (fun _ => bot_le) hb
  have hal := (CompleteLattice.summable.hasSum (f := a)).tendsto_sum_nat.add hz
  have hdl := (tendsto_const_nhds (x := h 0) (f := (atTop : Filter ℕ))).add (CompleteLattice.summable.hasSum (f := d)).tendsto_sum_nat
  have hEq := tendsto_nhds_unique (hal.congr htel) hdl
  rw [U, lintegral_sum_measure, lintegral_sum_measure]
  exact ⟨hta, htd, by simpa only [add_zero, h0] using hEq⟩

theorem up_kernel_eq (F : Measure ℝ) (b x : ℝ) :
    up F b x = ExcursionFluxPotential.upKernel F (x-b) := by
  unfold up ExcursionFluxPotential.upKernel
  simp only [sub_nonpos, neg_sub]

theorem down_kernel_eq (F : Measure ℝ) (b x : ℝ) :
    down F b x = ExcursionFluxPotential.downKernel F (x-b) := by
  unfold down ExcursionFluxPotential.downKernel
  simp only [sub_pos, neg_sub]

theorem flux_tilted (ν : Measure NNReal) {κ p : ℝ} (hp : 0 < p) (hpk : p < κ)
    (hr : ∫⁻ a, density κ a ∂ν = 1) (hm : (∫⁻ a, density p a ∂ν) < 1) (b : ℝ) :
    let F := tiltedLog ν κ
    (∫⁻ x, ExcursionFluxPotential.upKernel F (x-b) ∂U F) ≠ ∞ ∧
    (∫⁻ x, ExcursionFluxPotential.downKernel F (x-b) ∂U F) ≠ ∞ ∧
    (∫⁻ x, ExcursionFluxPotential.upKernel F (x-b) ∂U F) =
      (if 0 ≤ b then 1 else 0) + (∫⁻ x, ExcursionFluxPotential.downKernel F (x-b) ∂U F) := by
  let _ := tiltedLog_prob ν hr
  have h := flux (tiltedLog ν κ) (sub_pos.mpr hpk)
    ((tiltedLog_lintegral ν hp hpk).trans_lt hm) b
  simpa only [up_kernel_eq, down_kernel_eq] using h

end
end ExcursionConvolutionFlux
