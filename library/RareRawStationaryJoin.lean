module

public import RarePhysicalMultiplier
public import RareStationaryAverage

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace RareRawStationaryJoin
open RareRawRN RarePhysicalMultiplier RareStationaryAverage ExcursionCoupling

variable {Y : Type*} [MeasurableSpace Y]

noncomputable def stepWord (A : Y → ℝ) (t : ℝ) (z : ℝ × Y) : ℝ :=
  F (A z.2) t z.1

noncomputable def logWord (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.log (1+x))

theorem stepWord_measurable {A : Y → ℝ} (hA : Measurable A) (t : ℝ) :
    Measurable (stepWord A t) :=
  ((hA.comp measurable_snd).mul (measurable_const.add measurable_fst)).div
    (measurable_const.add measurable_fst)

theorem logWord_measurable : Measurable logWord :=
  (measurable_const.add measurable_id).log.ennreal_ofReal

omit [MeasurableSpace Y] in
theorem traj_le_pairCost (A : Y → ℝ) (t : ℝ) (n : ℕ) (x y : ℝ) (w : Word Y n) :
    traj (stepWord A t) logWord n (x,w) ≤
      traj (stepWord A t) logWord n (y,w) + pairCost A t x y n w := by
  induction n generalizing x y with
  | zero => simp [traj,pairCost]
  | succ n ih =>
    rcases w with ⟨z,zs⟩
    have hlog :
        logWord x ≤ logWord y + ENNReal.ofReal |Real.log (1+x)-Real.log (1+y)| := by
      calc
        _ ≤ ENNReal.ofReal (Real.log (1+y) + |Real.log (1+x)-Real.log (1+y)|) :=
          ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (Real.log (1+x)-Real.log (1+y))])
        _ ≤ _ := ENNReal.ofReal_add_le
    change logWord x + traj (stepWord A t) logWord n (F (A z) t x,zs) ≤
      logWord y + traj (stepWord A t) logWord n (F (A z) t y,zs) +
      (ENNReal.ofReal |Real.log (1+x)-Real.log (1+y)| + pairCost A t (F (A z) t x) (F (A z) t y) n zs)
    simpa only [add_assoc, add_left_comm, add_comm] using
      add_le_add hlog (ih (F (A z) t x) (F (A z) t y) zs)

omit [MeasurableSpace Y] in
theorem pairCost_symm (A : Y → ℝ) (t : ℝ) (n : ℕ) (x y : ℝ) (w : Word Y n) :
    pairCost A t x y n w = pairCost A t y x n w := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rcases w with ⟨z,zs⟩
    simp only [pairCost]
    rw [abs_sub_comm (Real.log (1+x)) (Real.log (1+y)), ih (F (A z) t x) (F (A z) t y) zs]

theorem stationary_log_sandwich (μ : Measure Y) [IsProbabilityMeasure μ]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ y ∂ρ, 0 ≤ y)
    (A : Y → ℝ) (hm : Measurable A) (hA : ∀ z, 0 ≤ A z)
    (r : ℝ≥0∞) (hr : (∫⁻ z, ENNReal.ofReal (A z) ∂μ) = r)
    {t x : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x)
    (hstat : Measure.map (stepWord A t) (ρ.prod μ) = ρ) (n : ℕ) :
    let R := meanTraj μ (stepWord A t) logWord n x
    let S := (n : ℝ≥0∞) * ∫⁻ y, logWord y ∂ρ
    let B := (∑ j ∈ Finset.range n, r^j) * ∫⁻ y, ENNReal.ofReal |x-y| ∂ρ
    R ≤ S + B ∧ S ≤ R + B := by
  dsimp only
  let g : ℝ × Word Y n → ℝ≥0∞ := fun z => pairCost A t x z.1 n z.2
  let f : ℝ × Word Y n → ℝ≥0∞ := traj (stepWord A t) logWord n
  let f₀ : ℝ × Word Y n → ℝ≥0∞ := fun z => f (x,z.2)
  have hg : Measurable g := (pairCost_measurable (A := A) hm t n).comp
    ((Measurable.prodMk (measurable_const : Measurable (fun _ : ℝ × Word Y n => x))
      measurable_fst).prodMk measurable_snd)
  have hf : Measurable f := traj_measurable (stepWord_measurable hm t) logWord_measurable n
  have hf₀ : Measurable f₀ := hf.comp (Measurable.prodMk
    (measurable_const : Measurable (fun _ : ℝ × Word Y n => x)) measurable_snd)
  have h₀ : (∫⁻ z, f₀ z ∂ρ.prod (nullWord μ n)) =
      meanTraj μ (stepWord A t) logWord n x := by
    rw [lintegral_prod _ hf₀.aemeasurable]
    change (∫⁻ _, meanTraj μ (stepWord A t) logWord n x ∂ρ) = _
    rw [lintegral_const, measure_univ, mul_one]
  have hs : (∫⁻ z, f z ∂ρ.prod (nullWord μ n)) =
      (n : ℝ≥0∞) * ∫⁻ y, logWord y ∂ρ :=
    stationary_sum ρ μ (stepWord_measurable hm t) logWord_measurable hstat n
  have habs : Measurable (fun y : ℝ => ENNReal.ofReal |x-y|) :=
    (continuous_abs.measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  have hb : (∫⁻ z, g z ∂ρ.prod (nullWord μ n)) ≤
      (∑ j ∈ Finset.range n, r^j) * ∫⁻ y, ENNReal.ofReal |x-y| ∂ρ := by
    rw [lintegral_prod _ hg.aemeasurable, ← lintegral_const_mul _ habs]
    apply lintegral_mono_ae
    filter_upwards [hρ] with y hy
    rw [mul_comm]
    exact pairCost_budget μ A hm hA r hr ht ht1 hx hy n
  refine ⟨?_,?_⟩
  · rw [← h₀, ← hs]
    calc
      _ ≤ ∫⁻ z, f z + g z ∂ρ.prod (nullWord μ n) := by
        apply lintegral_mono
        intro z
        exact traj_le_pairCost A t n x z.1 z.2
      _ ≤ _ := by rw [lintegral_add_left hf]; exact add_le_add_right hb _
  · rw [← h₀, ← hs]
    calc
      _ ≤ ∫⁻ z, f₀ z + g z ∂ρ.prod (nullWord μ n) := by
        apply lintegral_mono
        intro z
        simpa only [f,f₀,g,pairCost_symm A t n z.1 x z.2] using
          traj_le_pairCost A t n z.1 x z.2
      _ ≤ _ := by rw [lintegral_add_left hf₀]; exact add_le_add_right hb _

end RareRawStationaryJoin
