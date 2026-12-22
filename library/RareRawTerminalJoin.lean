module

public import RareRawStationaryJoin
public import RareExcursionTerminalMean
public import ExcursionPhysicalLambda
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace RareRawStationaryJoin
open RareRawRN RarePhysicalMultiplier RareStationaryAverage ExcursionCoupling
variable {Y : Type*} [MeasurableSpace Y]

noncomputable def terminalWord (A : Y → ℝ) (t : ℝ) :
    (n : ℕ) → ℝ × Word Y n → ℝ
  | 0, (x,_) => x
  | n+1, (x,y,ys) => terminalWord A t n (stepWord A t (x,y),ys)

theorem terminalWord_measurable (A : Y → ℝ) (hm : Measurable A) (t : ℝ) (n : ℕ) :
    Measurable (terminalWord A t n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have h : Measurable (fun z : ℝ × (Y × Word Y n) => (z.1,z.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact ih.comp (((stepWord_measurable hm t).comp h).prodMk (measurable_snd.comp measurable_snd))

omit [MeasurableSpace Y] in
theorem stepWord_nonneg (A : Y → ℝ) (hA : ∀ z, 0 ≤ A z)
    {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (z : Y) : 0 ≤ stepWord A t (x,z) :=
  div_nonneg (mul_nonneg (hA z) (add_nonneg ht hx)) (add_nonneg zero_le_one hx)

omit [MeasurableSpace Y] in
theorem terminalWord_nonneg (A : Y → ℝ) (hA : ∀ z, 0 ≤ A z)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (w : Word Y n) :
    0 ≤ terminalWord A t n (x,w) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih _ (stepWord_nonneg A hA ht hx w.1) w.2

theorem D_const (r : ℝ≥0∞) (n : ℕ) :
    RareExcursionTerminalMean.D (fun _ => r) n = r * ∑ j ∈ Finset.range n, r^j := by
  induction n with
  | zero => simp [RareExcursionTerminalMean.D]
  | succ n ih =>
    rw [RareExcursionTerminalMean.D, ih, Finset.sum_range_succ', pow_zero,
      Finset.mul_sum]
    simp only [pow_succ']
    ac_rfl

theorem terminalWord_mean (μ : Measure Y) [IsProbabilityMeasure μ] (A : Y → ℝ)
    (hm : Measurable A) (hA : ∀ z, 0 ≤ A z)
    (r : ℝ≥0∞) (hr : (∫⁻ z, ENNReal.ofReal (A z) ∂μ) = r)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∫⁻ z, ENNReal.ofReal (terminalWord A t n (x,z)) ∂nullWord μ n) ≤
      ENNReal.ofReal t * RareExcursionTerminalMean.D (fun _ => r) n + r^n * ENNReal.ofReal x := by
  induction n generalizing x with
  | zero =>
    have hμ := null_probability μ 0
    simp [terminalWord,RareExcursionTerminalMean.D, hμ.measure_univ]
  | succ n ih =>
    let d := RareExcursionTerminalMean.D (fun _ => r) n
    let g := fun y : Y => ENNReal.ofReal (A y)
    let a := ENNReal.ofReal t
    let b := ENNReal.ofReal x
    have hgm : Measurable g := hm.ennreal_ofReal
    have hTm : Measurable (fun z : Y × Word Y n =>
        ENNReal.ofReal (terminalWord A t (n+1) (x,z))) :=
      ((terminalWord_measurable A hm t (n+1)).comp
        (Measurable.prodMk (measurable_const : Measurable (fun _ : Y × Word Y n => x))
          measurable_id)).ennreal_ofReal
    change (∫⁻ z : Y × Word Y n, ENNReal.ofReal (terminalWord A t (n+1) (x,z))
      ∂μ.prod (nullWord μ n)) ≤ _
    rw [lintegral_prod _ hTm.aemeasurable]
    calc
      _ ≤ ∫⁻ y, a*d + (r^n*(a+b))*g y ∂μ := by
        apply lintegral_mono
        intro y
        change (∫⁻ z, ENNReal.ofReal (terminalWord A t n (stepWord A t (x,y),z))
           ∂nullWord μ n) ≤ _
        have hNN := stepWord_nonneg A hA ht hx y
        have hUP : stepWord A t (x,y) ≤ A y*(t+x) := by
          unfold stepWord F
          exact (div_le_iff₀ (by positivity : 0 < 1+x)).2 (by
            nlinarith [mul_nonneg hx (mul_nonneg (hA y) (add_nonneg ht hx))])
        calc
          _ ≤ a*d + r^n * ENNReal.ofReal (stepWord A t (x,y)) := ih _ hNN
          _ ≤ a*d + r^n * ENNReal.ofReal (A y*(t+x)) :=
            add_le_add_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal hUP) _) _
          _ = _ := by
            rw [ENNReal.ofReal_mul (hA y), ENNReal.ofReal_add ht hx]
            dsimp [a,b,g]
            ac_rfl
      _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hgm, hr]
        dsimp [a,b,d]
        rw [D_const r n, D_const r (n+1), Finset.sum_range_succ, pow_succ]
        ring

theorem terminalWord_log_mean (μ : Measure Y) [IsProbabilityMeasure μ] (A : Y → ℝ)
    (hm : Measurable A) (hA : ∀ z, 0 ≤ A z)
    (r : ℝ≥0∞) (hr : (∫⁻ z, ENNReal.ofReal (A z) ∂μ) = r)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (K : ℝ) (hK : 0 ≤ K) :
    (∫⁻ z, ENNReal.ofReal (Real.log (1+K*terminalWord A t n (x,z))) ∂nullWord μ n) ≤
      ENNReal.ofReal K *
        (ENNReal.ofReal t * RareExcursionTerminalMean.D (fun _ => r) n + r^n * ENNReal.ofReal x) := by
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal K * ENNReal.ofReal (terminalWord A t n (x,z)) ∂nullWord μ n := by
      apply lintegral_mono
      intro z
      have hnn := terminalWord_nonneg A hA ht n x hx z
      change ENNReal.ofReal (Real.log (1+K*terminalWord A t n (x,z))) ≤
        ENNReal.ofReal K * ENNReal.ofReal (terminalWord A t n (x,z))
      rw [← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal (by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+K*terminalWord A t n (x,z))])
    _ ≤ _ := by
      have hm' : Measurable (fun z : Word Y n => ENNReal.ofReal (terminalWord A t n (x,z))) :=
        ((terminalWord_measurable A hm t n).comp
          (Measurable.prodMk (measurable_const : Measurable (fun _ : Word Y n => x))
            measurable_id)).ennreal_ofReal
      rw [lintegral_const_mul _ hm']
      exact mul_le_mul_right (terminalWord_mean μ A hm hA r hr ht n x hx) _

theorem actualStationaryWord {Ω : Type*} [MeasurableSpace Ω]
    (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀] (μ : Measure Y) [IsProbabilityMeasure μ]
    (A : Y → ℝ) (hAm : Measurable A)
    (B : ℕ → Ω → ℝ) (hBm : ∀ j, Measurable (B j)) (hB : ∀ j ω, 0 ≤ B j ω)
    (hi : iIndepFun B ν₀) (hd : ∀ j, Measure.map (B j) ν₀ = Measure.map A μ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let W : Ω → ℝ := fun w => ExcursionNonlinearStationary.limit t (fun j => B (j+1) w)
    let ρ := Measure.map W ν₀
    Measure.map (stepWord A t) (ρ.prod μ) = ρ := by
  dsimp only
  let W : Ω → ℝ := fun w => ExcursionNonlinearStationary.limit t (fun j => B (j+1) w)
  let ρ := Measure.map W ν₀
  have hW : Measurable W := ExcursionNonlinearStationary.limit_measurable ht
    (fun j => B (j+1)) (fun j => hBm (j+1)) (fun j ω => hB (j+1) ω)
  have hP : Measurable (fun a : ℝ × Y => (a.1,A a.2)) :=
    measurable_fst.prodMk (hAm.comp measurable_snd)
  have hI := (ExcursionNonlinearStationary.head_independent_nonlinear_tail ν₀ ht B hBm hB hi).symm
  have hpair := IndepFun.map_prod_eq_prod_map_map hW.aemeasurable (hBm 0).aemeasurable hI
  have hmap : Measure.map (fun a : ℝ × Y => (a.1,A a.2)) (ρ.prod μ) =
      ρ.prod (Measure.map A μ) := by
    have he : (fun a : ℝ × Y => (a.1,A a.2)) = Prod.map id A := by
      funext z
      rcases z with ⟨x,y⟩
      rfl
    rw [he, ← Measure.map_prod_map ρ μ measurable_id hAm, Measure.map_id]
  let m : ℝ × ℝ → ℝ := fun z => F z.2 t z.1
  have hm : Measurable m := stepWord_measurable measurable_id t
  have hcomp : stepWord A t = m ∘ (fun a : ℝ × Y => (a.1,A a.2)) := rfl
  rw [hcomp, ← Measure.map_map hm hP, hmap, ← hd 0, ← hpair,
    Measure.map_map hm (hW.prodMk (hBm 0))]
  exact ExcursionNonlinearStationary.stationary_nonlinear_distribution ν₀ ht B hBm hB hi
      (fun j => (hd j).trans (hd 0).symm)

end RareRawStationaryJoin
