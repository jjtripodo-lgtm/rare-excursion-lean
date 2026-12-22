module

public import RareHeavyHellinger
public import RareActualShellCutoff
public import RarePoissonLikelihoodJoin

@[expose] public section

open MeasureTheory Filter
open scoped Topology
namespace RareHeavyHellinger
open RareCutoffCompound

theorem shell_affinity {κ R h : ℝ} (hk1 : 1 < κ) (hk2 : κ < 2) (hR : 0 < R)
    (hh : 0 ≤ h) (g : (ℕ → CountMarks ℝ) → ℝ)
    (hi : Integrable (fun w => Real.exp (g w)) (fullTape κ R))
    (hL1 : Tendsto (fun n => ∫ w, |Real.exp (shellCutoff κ R h n w)-Real.exp (g w)| ∂fullTape κ R)
      atTop (𝓝 0)) :
    (∫ w, Real.sqrt (Real.exp (g w)) ∂fullTape κ R) =
      Real.exp (-(∫ x, H h x ∂RarePoissonIntensity.intensity κ R)/2) := by
  let := fullTape_probability (by linarith : 0 < κ) hR
  apply common_tape_affinity (fullTape κ R) hk1 hk2 hR hh
    (fun n => shellCutoff κ R h (n+1)) g
    (fun _ => shellCutoff_measurable κ R h _)
    (physical_cutoff_law hk1 hk2 hR hh) hi
  exact hL1.comp (tendsto_add_atTop_nat 1)

theorem actual_heavy_exposure_ends {κ h : ℝ} (hk1 : 1 < κ) (hk2 : κ < 2)
    (hh : 0 < h)
    (g : ℝ → (ℕ → CountMarks ℝ) → ℝ)
    (hi : ∀ R > 0, Integrable (fun w => Real.exp (g R w)) (fullTape κ R))
    (hm : ∀ R > 0, (∫ w, Real.exp (g R w) ∂fullTape κ R) = 1)
    (hL1 : ∀ R > 0, Tendsto
      (fun n => ∫ w, |Real.exp (shellCutoff κ R h n w)-Real.exp (g R w)| ∂fullTape κ R)
      atTop (𝓝 0)) :
    let r := fun R => ∫ w, min 1 (Real.exp (g R w)) ∂fullTape κ R
    Tendsto r (𝓝[>] (0:ℝ)) (𝓝 1) ∧ Tendsto r atTop (𝓝 0) := by
  let rpos (R : ℝ) := if 0 < R then R else 1
  have hRpos (R : ℝ) : 0 < rpos R := by
    unfold rpos
    split <;> linarith
  let Q (R : ℝ) := fullTape κ (rpos R)
  let L (R : ℝ) (w : ℕ → CountMarks ℝ) := Real.exp (g (rpos R) w)
  let : ∀ R, IsProbabilityMeasure (Q R) :=
    fun R => fullTape_probability (by linarith) (hRpos R)
  let c := (∫ x, H h x ∂RarePoissonIntensity.intensity κ 1)/2
  have hc : 0 < c := half_pos (h_pos hk1 hk2 (by norm_num) hh)
  have haff (R : ℝ) (hR : 0 < R) :
      (∫ w, Real.sqrt (L R w) ∂Q R) = Real.exp (-c*R) := by
    dsimp [Q,L,rpos]
    rw [ite_eq_left hR, shell_affinity hk1 hk2 hR hh.le (g R) (hi R hR) (hL1 R hR),
      intensity_H_scale hR.le]
    congr 1
    dsimp [c]
    ring
  obtain ⟨hzero,hinf⟩ := overlap_exposure_limits Q L
    (fun R _ => hi (rpos R) (hRpos R))
    (fun _ _ _ => (Real.exp_pos _).le)
    (fun R _ => hm (rpos R) (hRpos R)) hc haff
  constructor
  · apply hzero.congr'
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0)] with R hR
    have hp : 0 < R := hR
    simp only [Q,L,rpos,ite_eq_left hp]
  · apply hinf.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    have hp : 0 < R := by linarith
    simp only [Q,L,rpos,ite_eq_left hp]

end RareHeavyHellinger
