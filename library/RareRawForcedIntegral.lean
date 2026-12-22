module

public import ExcursionGeneralLog
public import ExcursionCoupling

@[expose] public section

namespace RareRawForced
noncomputable def update (a q r x : ℝ) : ℝ :=
  ExcursionCoupling.F (q*r/(1-a)) (RareRawHMM.parameter a q) x
noncomputable def terminalOdds (a q x : ℝ) (rs : List ℝ) : ℝ :=
  rs.foldl (fun y r => update a q r y) x
noncomputable def runLog (a q x : ℝ) : List ℝ → ℝ
  | [] => 0
  | r :: rs => Real.log (1+x) + runLog a q (update a q r x) rs

theorem odds_log_join (a q : ℝ) (w : ℝ × ℝ) (rs : List ℝ)
    (ha : 0 ≤ a) (ha1 : a < 1) (hq : 0 < q) (hq1 : q < 1)
    (hr : ∀ r ∈ rs, 0 ≤ r) (hu : 0 < w.1) (hv : 0 ≤ w.2) :
    RareRawHMM.odds a q (RareRawHMM.forward a q w rs) =
      terminalOdds a q (RareRawHMM.odds a q w) rs ∧
    RareRawHMM.logIncrements a q w rs = runLog a q (RareRawHMM.odds a q w) rs := by
  induction rs generalizing w with
  | nil => constructor <;> rfl
  | cons r rs ih =>
    have hp := RareRawHMM.stepPos ha ha1 hq.le hq1 (hr r (by simp)) hu hv
    have ho : RareRawHMM.odds a q (RareRawHMM.step a q r w) =
        update a q r (RareRawHMM.odds a q w) :=
      RareRawHMM.odds_step a q r w.1 w.2 (ne_of_lt ha1) hq.ne' hu.ne' hp.1.ne'
    obtain ⟨h₁, h₂⟩ := ih (RareRawHMM.step a q r w)
      (fun z hz => hr z (by simp [hz])) hp.1 hp.2
    rw [ho] at h₁ h₂
    exact ⟨h₁, congrArg (fun z => Real.log (1+RareRawHMM.odds a q w)+z) h₂⟩

theorem raw_forced_log (a q : ℝ) (rs : List ℝ)
    (ha : 0 ≤ a) (ha1 : a < 1) (hq : 0 < q) (hq1 : q < 1)
    (hr : ∀ r ∈ rs, 0 ≤ r) :
    let w := RareRawHMM.stationary a q
    let x := a/(1-a)
    Real.log (w.1*RareRawHMM.hidden a q rs false + w.2*RareRawHMM.hidden a q rs true) =
      Real.log ((1-q)/(1-q+a)) + (rs.length : ℝ)*Real.log (1-a) +
      runLog a q x rs + Real.log (1+(1-a)*terminalOdds a q x rs/(1-q)) := by
  dsimp only
  have hp : 0 < 1-q := sub_pos.mpr hq1
  have hd := add_pos_of_pos_of_nonneg hp ha
  have hu : 0 < (RareRawHMM.stationary a q).1 := div_pos hp hd
  have hv : 0 ≤ (RareRawHMM.stationary a q).2 := div_nonneg ha hd.le
  obtain ⟨hh₁,hh₂⟩ := odds_log_join a q (RareRawHMM.stationary a q) rs ha ha1 hq hq1 hr hu hv
  rw [RareRawHMM.stationary_odds a q ha1.ne hq1.ne hd.ne'] at hh₁ hh₂
  rw [RareRawHMM.rawLogLikelihood a q rs ha ha1 hq.le hq1 hr, hh₁, hh₂]

end RareRawForced

open MeasureTheory
namespace RareRawForced
variable {Y : Type*} [MeasurableSpace Y]
open RareRawRN

theorem integrated_forced_raw (a q : ℝ) (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ν ≪ μ) (n : Nat)
    (ha : 0 ≤ a) (ha1 : a < 1) (hq : 0 < q) (hq1 : q < 1) :
    let Q := nullWord μ n
    let P := observedWord (transition a q) μ ν (stationary a q) n
    let x₀ := a/(1-a)
    (∫ x, -Real.log ((P.rnDeriv Q x).toReal) ∂Q) =
      ∫ x, -(Real.log ((1-q)/(1-q+a)) + (n : ℝ)*Real.log (1-a) +
        runLog a q x₀ (ratios (fun y => (ν.rnDeriv μ y).toReal) n x) +
        Real.log (1+(1-a)*terminalOdds a q x₀
          (ratios (fun y => (ν.rnDeriv μ y).toReal) n x)/(1-q))) ∂Q := by
  apply integral_congr_ae
  filter_upwards [raw_general_log a q μ ν h n ha ha1 hq.le hq1] with x hx
  let xs := ratios (fun y => (ν.rnDeriv μ y).toReal) n x
  have hxs : ∀ y ∈ xs, 0 ≤ y :=
    ratios_nonneg _ (fun _ => ENNReal.toReal_nonneg) n x
  have hp : 0 < 1-q := sub_pos.mpr hq1
  have hd := add_pos_of_pos_of_nonneg hp ha
  have hu : 0 < (RareRawHMM.stationary a q).1 := div_pos hp hd
  have hv : 0 ≤ (RareRawHMM.stationary a q).2 := div_nonneg ha hd.le
  obtain ⟨hh₁,hh₂⟩ := odds_log_join a q (RareRawHMM.stationary a q) xs ha ha1 hq hq1 hxs hu hv
  rw [RareRawHMM.stationary_odds a q ha1.ne hq1.ne hd.ne'] at hh₁ hh₂
  dsimp only at hx ⊢
  rw [hx]
  change -(Real.log ((1-q)/(1-q+a)) + (n : ℝ)*Real.log (1-a) +
    RareRawHMM.logIncrements a q (RareRawHMM.stationary a q) xs +
    Real.log (1+(1-a)*RareRawHMM.odds a q
      (RareRawHMM.forward a q (RareRawHMM.stationary a q) xs)/(1-q))) = _
  rw [hh₁, hh₂]
end RareRawForced
