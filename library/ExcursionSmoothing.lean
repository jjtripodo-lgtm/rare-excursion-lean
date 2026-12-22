module

public import ExcursionNonarithmeticRigidity
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Sequences
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal
namespace ExcursionSmoothing
theorem lipschitz_subseq (u : ℕ → ℝ → ℝ) (K : ℝ≥0) (C : ℝ)
    (hLip : ∀ n, LipschitzWith K (u n)) (hB : ∀ n x, |u n x| ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ LipschitzWith K g ∧
      (∀ x, |g x| ≤ C) ∧ ∀ x, Tendsto (fun n => u (φ n) x) atTop (𝓝 (g x)) := by
  let B : Set (ℚ → ℝ) := {v | ∀ q, v q ∈ Icc (-C) C}
  have hcomp : IsCompact B := by
    simpa [B, Set.pi] using (isCompact_pi_infinite (fun _ : ℚ => isCompact_Icc (a := -C) (b := C)))
  let w (n : ℕ) (q : ℚ) := u n (q:ℝ)
  have hw (n : ℕ) : w n ∈ B := fun q => abs_le.mp (hB n q)
  obtain ⟨v, _, φ, hφ, hv⟩ := hcomp.tendsto_subseq hw
  have hq (q : ℚ) : Tendsto (fun n => u (φ n) (q:ℝ)) atTop (𝓝 (v q)) :=
    tendsto_pi_nhds.mp hv q
  have hc (x : ℝ) : CauchySeq (fun n => u (φ n) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hδ : 0 < ε / (4*((K:ℝ)+1)) := by positivity
    obtain ⟨_, hqclose, ⟨q, rfl⟩⟩ := Metric.dense_iff.mp
      (Rat.denseRange_cast : DenseRange (fun q : ℚ => (q:ℝ))) x _ hδ
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hq q).cauchySeq (ε/2) (by linarith)
    refine ⟨N, fun i hi j hj => ?_⟩
    have h1 := (hLip (φ i)).dist_le_mul x (q:ℝ)
    have h2 := (hLip (φ j)).dist_le_mul (q:ℝ) x
    have h3 := hN i hi j hj
    have hδ' : dist x (q:ℝ) < ε / (4*((K:ℝ)+1)) := by simpa [Metric.mem_ball, dist_comm] using hqclose
    rw [dist_comm (q:ℝ) x] at h2
    have hstep : (K:ℝ) * dist x (q:ℝ) < ε/4 := by
      have h := (lt_div_iff₀ (show 0 < 4*((K:ℝ)+1) by positivity)).mp hδ'
      nlinarith [dist_nonneg (x:=x) (y:=(q:ℝ))]
    have ht1 := dist_triangle (u (φ i) x) (u (φ i) q) (u (φ j) x)
    have ht2 := dist_triangle (u (φ i) q) (u (φ j) q) (u (φ j) x)
    linarith
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨φ,g,hφ,LipschitzWith.of_dist_le_mul ?_,?_,hg⟩
  · intro x y
    exact le_of_tendsto ((hg x).dist (hg y))
      (Eventually.of_forall fun n => (hLip (φ n)).dist_le_mul x y)
  · intro x
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hg x))
      (Eventually.of_forall fun n => hB (φ n) x)
theorem harmonic_translate_limit (ν : Measure ℝ) [IsFiniteMeasure ν]
    (f r g : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hB : ∀ x, |f x| ≤ C)
    (v : ℕ → ℝ) (hv : Tendsto v atTop atTop)
    (hr : Tendsto r atTop (𝓝 0))
    (heq : ∀ x, f x = r x + ∫ y, f (x-y) ∂ν)
    (hg : ∀ x, Tendsto (fun n => f (v n+x)) atTop (𝓝 (g x))) :
    ∀ x, (∫ y, g (x-y) ∂ν) = g x := by
  intro x
  have hj : Tendsto (fun n => ∫ y, f (v n + (x-y)) ∂ν) atTop (𝓝 (∫ y, g (x-y) ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hf.comp (measurable_const.add (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (integrable_const C)
      (fun n => Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB _)
      (Eventually.of_forall fun y => hg (x-y))
  have hvanish := hr.comp (tendsto_atTop_add_const_right atTop x hv)
  have hsum := hvanish.add hj
  simp only [zero_add] at hsum
  have hh : (fun n => r (v n+x) + ∫ y, f (v n+(x-y)) ∂ν) = fun n => f (v n+x) := by
    funext n
    conv_rhs => rw [heq]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by dsimp; rw [add_sub_assoc]
  simp only [Function.comp_apply, hh] at hsum
  exact tendsto_nhds_unique (hg x) hsum |>.symm
theorem subseq_harmonic (ν : Measure ℝ) [IsFiniteMeasure ν] (f r : ℝ → ℝ) (K : ℝ≥0)
    (C : ℝ) (hLip : LipschitzWith K f) (hB : ∀ x, |f x| ≤ C)
    (v : ℕ → ℝ) (hv : Tendsto v atTop atTop)
    (hr : Tendsto r atTop (𝓝 0))
    (heq : ∀ x, f x = r x + ∫ y, f (x-y) ∂ν) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ LipschitzWith K g ∧
      (∀ x, |g x| ≤ C) ∧ (∀ x, Tendsto (fun n => f (v (φ n)+x)) atTop (𝓝 (g x))) ∧
      ∀ x, (∫ y, g (x-y) ∂ν) = g x := by
  obtain ⟨φ,g,hφ,hgLip,hgB,hg⟩ := lipschitz_subseq (fun n x => f (v n+x)) K C
    (fun n => LipschitzWith.of_dist_le_mul (fun x y => by
      simpa only [dist_add_left] using hLip.dist_le_mul (v n+x) (v n+y)))
    (fun n x => hB _)
  exact ⟨φ,g,hφ,hgLip,hgB,hg,
    harmonic_translate_limit ν f r g hLip.continuous.measurable C hB (v ∘ φ)
      (hv.comp hφ.tendsto_atTop) hr heq hg⟩
theorem subseq_constant (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hna : ∀ c : ℝ, 0 < c → ¬ (∀ᵐ x ∂ν, x ∈ AddSubgroup.zmultiples c))
    (f r : ℝ → ℝ) (K : ℝ≥0) (C : ℝ) (hLip : LipschitzWith K f) (hB : ∀ x, |f x| ≤ C)
    (v : ℕ → ℝ) (hv : Tendsto v atTop atTop) (hr : Tendsto r atTop (𝓝 0))
    (heq : ∀ x, f x = r x + ∫ y, f (x-y) ∂ν) :
    ∃ (φ : ℕ → ℕ) (c : ℝ), StrictMono φ ∧ |c| ≤ C ∧
      ∀ x, Tendsto (fun n => f (v (φ n)+x)) atTop (𝓝 c) := by
  obtain ⟨φ,g,hφ,hgLip,hgB,hg,hh⟩ := subseq_harmonic ν f r K C hLip hB v hv hr heq
  let q (x : ℝ) := g (-x)
  have hq : ∀ x, (∫ y, q (x+y) ∂ν) = q x := by
    intro x
    simpa [q, neg_add, sub_eq_add_neg, add_comm] using hh (-x)
  have hconst := ExcursionHarmonicEnergy.nonarithmetic_bounded_harmonic_constant ν hna q
    (hgLip.continuous.comp continuous_neg) C (fun x => hgB (-x)) hq
  refine ⟨φ,g 0,hφ,hgB 0,fun x => ?_⟩
  have hx : g x = g 0 := by simpa [q] using hconst (-x) 0
  simpa only [hx] using hg x
theorem tendsto_of_pin (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hna : ∀ c : ℝ, 0 < c → ¬ (∀ᵐ x ∂ν, x ∈ AddSubgroup.zmultiples c))
    (f r : ℝ → ℝ) (K : ℝ≥0) (C L : ℝ) (hLip : LipschitzWith K f)
    (hB : ∀ x, |f x| ≤ C) (hr : Tendsto r atTop (𝓝 0))
    (heq : ∀ x, f x = r x + ∫ y, f (x-y) ∂ν)
    (hpin : ∀ (v : ℕ → ℝ) (c : ℝ), Tendsto v atTop atTop →
      (∀ x, Tendsto (fun n => f (v n+x)) atTop (𝓝 c)) → c = L) :
    Tendsto f atTop (𝓝 L) := by
  by_contra hbad
  rw [Metric.tendsto_atTop] at hbad
  push Not at hbad
  obtain ⟨ε,hε,hh⟩ := hbad
  choose v hv hbadn using fun n : ℕ => hh (n:ℝ)
  have hv' : Tendsto v atTop atTop :=
    tendsto_atTop_mono hv tendsto_natCast_atTop_atTop
  obtain ⟨φ,c,hφ,_,hc⟩ := subseq_constant ν hna f r K C hLip hB v hv' hr heq
  have hcl := hpin (v ∘ φ) c (hv'.comp hφ.tendsto_atTop) hc
  have hh0 : Tendsto (fun n => f (v (φ n))) atTop (𝓝 L) := by
    simpa only [add_zero,hcl] using hc 0
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hh0 ε hε
  exact (not_lt_of_ge (hbadn (φ N))) (hN N le_rfl)
end ExcursionSmoothing
