module

public import RareRawRN
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace RareStationaryAverage
open RareRawRN
universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]

noncomputable def traj (F : X × Y → X) (g : X → ℝ≥0∞) :
    (n : Nat) → X × Word Y n → ℝ≥0∞
  | 0, _ => 0
  | n+1, (x,y,ys) => g x + traj F g n (F (x,y),ys)

theorem traj_measurable {F : X × Y → X} {g : X → ℝ≥0∞}
    (hF : Measurable F) (hg : Measurable g) (n : Nat) : Measurable (traj F g n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h : Measurable (fun z : X × (Y × Word Y n) => (z.1, z.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact (hg.comp measurable_fst).add (ih.comp
      ((hF.comp h).prodMk (measurable_snd.comp measurable_snd)))

noncomputable def meanTraj (μ : Measure Y) (F : X × Y → X) (g : X → ℝ≥0∞)
    (n : Nat) (x : X) : ℝ≥0∞ :=
  ∫⁻ z, traj F g n (x,z) ∂nullWord μ n

theorem meanTraj_measurable (μ : Measure Y) [IsProbabilityMeasure μ]
    {F : X × Y → X} {g : X → ℝ≥0∞} (hF : Measurable F) (hg : Measurable g) (n : Nat) :
    Measurable (meanTraj μ F g n) :=
  (traj_measurable hF hg n).lintegral_prod_right'

theorem meanTraj_succ (μ : Measure Y) [IsProbabilityMeasure μ]
    {F : X × Y → X} {g : X → ℝ≥0∞} (hF : Measurable F) (hg : Measurable g)
    (n : Nat) (x : X) :
    meanTraj μ F g (n+1) x = g x + ∫⁻ y, meanTraj μ F g n (F (x,y)) ∂μ := by
  have m : Measurable (fun z : Y × Word Y n => traj F g (n+1) (x,z)) :=
    (traj_measurable hF hg (n+1)).comp (Measurable.prodMk
      (measurable_const : Measurable (fun _ : Y × Word Y n => x)) measurable_id)
  unfold meanTraj
  change (∫⁻ z : Y × Word Y n, traj F g (n+1) (x,z) ∂μ.prod (nullWord μ n)) = _
  rw [lintegral_prod _ m.aemeasurable]
  have hQ := null_probability μ n
  have he : (fun y => ∫⁻ z, traj F g (n+1) (x,y,z) ∂nullWord μ n) =
      fun y => g x + ∫⁻ z, traj F g n (F (x,y),z) ∂nullWord μ n := by
    funext y
    change (∫⁻ z, g x + traj F g n (F (x,y),z) ∂nullWord μ n) = _
    rw [lintegral_add_left measurable_const, lintegral_const, hQ.measure_univ, mul_one]
  rw [he, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

theorem stationary_sum (ρ : Measure X) [IsProbabilityMeasure ρ]
    (μ : Measure Y) [IsProbabilityMeasure μ]
    {F : X × Y → X} {g : X → ℝ≥0∞} (hF : Measurable F) (hg : Measurable g)
    (hstat : Measure.map F (ρ.prod μ) = ρ) (n : Nat) :
    (∫⁻ z : X × Word Y n, traj F g n z ∂ρ.prod (nullWord μ n)) =
      (n : ℝ≥0∞) * ∫⁻ x, g x ∂ρ := by
  rw [lintegral_prod _ (traj_measurable hF hg n).aemeasurable]
  change (∫⁻ x, meanTraj μ F g n x ∂ρ) = _
  induction n with
  | zero => simp [meanTraj,traj]
  | succ n ih =>
    have hm := meanTraj_measurable μ hF hg n
    simp_rw [meanTraj_succ μ hF hg]
    rw [lintegral_add_left hg, ← lintegral_prod (fun z => meanTraj μ F g n (F z)) (hm.comp hF).aemeasurable,
      ← lintegral_map hm hF, hstat, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

end RareStationaryAverage
