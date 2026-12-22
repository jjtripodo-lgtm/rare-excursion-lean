module

public import RarePoissonShellInputs
public import RareCutoffPowerMoment
public import RareCompactExperiment

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory
namespace RareCutoffCompound
open RareCommonLikelihood RareFiniteCharacteristicGrid RareCompactExperiment RareBlockCharacteristic
noncomputable section

def fullTape (κ R : ℝ) : Measure (ℕ → CountMarks ℝ) :=
  Measure.infinitePi (shellTape κ R)

theorem fullTape_probability {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    IsProbabilityMeasure (fullTape κ R) := by
  let : ∀ i, IsProbabilityMeasure (shellTape κ R i) := fun i => shellTape_prob hκ hR i
  exact inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (shellTape κ R)))

def shellCutoff (κ R h : ℝ) (n : ℕ) (w : ℕ → CountMarks ℝ) :=
  cutoffLog (shellLog κ R) (shellDrift κ R) h n w

theorem shellCutoff_measurable (κ R h : ℝ) (n : ℕ) :
    Measurable (shellCutoff κ R h n) :=
  (Finset.measurable_sum _ (fun i _ => (shellLog_measurable κ R h i).comp
    (measurable_pi_apply i))).add measurable_const

@[simp] theorem shellCutoff_zero (κ R h : ℝ) (w : ℕ → CountMarks ℝ) :
    shellCutoff κ R h 0 w = 0 := by simp [shellCutoff,cutoffLog,shellDrift]

-- Budget for joining the actual compensated tape and cutoff moment statements.
set_option maxHeartbeats 850000 in
theorem common_heavy_from_finite {κ R H : ℝ} (hk1 : 1 < κ) (hk2 : κ < 2)
    (hR : 0 < R) (hH : 0 ≤ H)
    (hmap : ∀ h ∈ Icc 0 H, ∀ n, (fullTape κ R).map (shellCutoff κ R h (n+1)) =
       levyLogLaw κ R h (delta n))
    (hchar : ∀ (k : ℕ) (h : Fin k → ℝ), (∀ j, h j ∈ Icc 0 H) → ∀ (t : Grid k) n,
      charFun ((fullTape κ R).map (logGrid (fun j => shellCutoff κ R (h j) (n+1)))) t =
        Complex.exp (∫ x, test t.ofLp h x ∂levyCut κ R (delta n))) :
    ∃ g : ℝ → (ℕ → CountMarks ℝ) → ℝ,
      (∀ h ∈ Icc 0 H, Measurable (g h)) ∧
      (∀ h ∈ Icc 0 H, Integrable (fun w => Real.exp (g h w)) (fullTape κ R)) ∧
      (∀ h ∈ Icc 0 H, (∫ w, Real.exp (g h w) ∂fullTape κ R)=1) ∧
      (∀ h ∈ Icc 0 H, Tendsto
        (fun n => ∫ w, |Real.exp (shellCutoff κ R h n w)-Real.exp (g h w)| ∂fullTape κ R)
        atTop (𝓝 0)) ∧
      ∀ (k : ℕ) (h : Fin k → ℝ), (∀ j, h j ∈ Icc 0 H) → ∀ t : Grid k,
        charFun ((fullTape κ R).map (logGrid (fun j => g (h j)))) t =
          Complex.exp (R • (∫ x in Ioi (0:ℝ), x^(-1-κ) • test t.ofLp h x)) := by
  classical
  let P := fullTape κ R
  let : IsProbabilityMeasure P := fullTape_probability (zero_lt_one.trans hk1) hR
  let D := Icc (0:ℝ) H
  let PP := shellTape κ R
  let : ∀ i, IsProbabilityMeasure (PP i) := fun i => shellTape_prob (zero_lt_one.trans hk1) hR i
  let X (h : D) := shellLog κ R h
  let d (h : D) := shellDrift κ R h
  let c (h : D) := ∫ x, logDrift h x ∂RarePoissonIntensity.intensity κ R
  have hInt (p h : ℝ) (n : ℕ) :
      (∫⁻ w, ENNReal.ofReal (Real.exp (p*shellCutoff κ R h n w)) ∂P) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (p*x)) ∂P.map (shellCutoff κ R h n) :=
    (lintegral_map ((measurable_const.mul measurable_id).exp.ennreal_ofReal)
      (shellCutoff_measurable κ R h n)).symm
  have h₁ (h : D) (n : ℕ) :
      (∫⁻ w, ENNReal.ofReal (Real.exp (shellCutoff κ R (h:ℝ) n w)) ∂P)=1 := by
    cases n with
    | zero => simp
    | succ n =>
      have E := hInt 1 h n.succ
      simp only [one_mul] at E
      rw [E,hmap h h.property n]
      exact cutoff_likelihood_mean_one hk1 hR (delta_pos n) h.property.1
  have hMoment (h : D) :
      ∃ p > (1:ℝ), ∃ B : ℝ,
      (∀ n, Integrable (fun w => Real.exp (p*shellCutoff κ R h n w)) P) ∧
      ∀ n, (∫ w, Real.exp (p*shellCutoff κ R h n w) ∂P) ≤ B := by
    let p := (1+κ)/2
    have hp : 1 < p := by dsimp [p]; linarith
    have hpκ : p < κ := by dsimp [p]; linarith
    let B := Real.exp (∫ x, ((1+(h:ℝ)*x)^p-1-p*(h:ℝ)*x) ∂RarePoissonIntensity.intensity κ R)
    have he (n : ℕ) :
        (∫⁻ w, ENNReal.ofReal (Real.exp (p*shellCutoff κ R h n.succ w)) ∂P) =
        ENNReal.ofReal (Real.exp (∫ x, (1+(h:ℝ)*x)^p-1-p*(h:ℝ)*x ∂levyCut κ R (delta n))) := by
      rw [hInt,hmap h h.property n]
      exact cutoff_likelihood_power hk1 hk2 hR (delta_pos n) h.property.1 hp hpκ
    refine ⟨p,hp,max 1 B,?_,?_⟩
    · intro n
      cases n with
      | zero => simp
      | succ n =>
        refine ⟨((shellCutoff_measurable κ R h _).const_mul p).exp.aestronglyMeasurable,?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le),he n]
        exact ENNReal.ofReal_lt_top
    · intro n
      cases n with
      | zero => simp
      | succ n =>
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
          (((shellCutoff_measurable κ R h _).const_mul p).exp.aestronglyMeasurable),he n,
          ENNReal.toReal_ofReal (Real.exp_pos _).le]
        exact (RareJumpMoment.cutoff_power_compensation_bound hp hpκ hk2 hR.le h.property.1
          (delta n)).trans (le_max_right _ _)
  have hi (h : D) (n : ℕ) : Integrable (fun w => Real.exp (shellCutoff κ R h n w)) P := by
    refine ⟨(shellCutoff_measurable κ R h n).exp.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le),h₁ h n]
    exact ENNReal.one_lt_top
  have hn (h : D) (n : ℕ) : (∫ w, Real.exp (shellCutoff κ R h n w) ∂P)=1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (hi h n).aestronglyMeasurable,h₁ h n,ENNReal.toReal_one]
  obtain ⟨G,mG,iG,uG,lG,cG⟩ := infinitePi_likelihood_process PP X
    (fun h i => shellLog_measurable κ R h i)
    (fun h i => (shellLog_moments hk1 hk2 hR h.property.1 i).1)
    (fun h i => (shellLog_moments hk1 hk2 hR h.property.1 i).2.1)
    (fun h => shellLog_summable hk1 hk2 hR h.property.1)
    d c (fun h => shellDrift_tendsto hk1 hk2 hR.le h.property.1)
    hi hn hMoment
  let g (h : ℝ) : (ℕ → CountMarks ℝ) → ℝ := if dh : h ∈ D then G ⟨h,dh⟩ else fun _ => 0
  have eg (h : ℝ) (hh : h∈D) : g h = G ⟨h,hh⟩ := dite_eq_left hh
  refine ⟨g,fun h hh => eg h hh ▸ mG ⟨h,hh⟩,fun h hh => ?_,
    fun h hh => ?_,fun h hh => ?_,?_⟩
  · rw [eg h hh]; exact iG ⟨h,hh⟩
  · rw [eg h hh]; exact uG ⟨h,hh⟩
  · rw [eg h hh]; exact lG ⟨h,hh⟩
  intro k h hh t
  let h' (j : Fin k) : D := ⟨h j,hh j⟩
  have Hg : (fun j => g (h j)) = fun j => G (h' j) := funext fun j => eg (h j) (hh j)
  have H₁ := (cG k h' t).comp (tendsto_add_atTop_nat 1)
  have H₂ := (cutoff_characteristic_to_mellin t.ofLp h hk1 hk2 hH hR.le hh).comp delta_tendsto
  have H₂' := H₂.congr (fun n => (hchar k h hh t n).symm)
  rw [Hg]
  exact tendsto_nhds_unique H₁ H₂'

end
end RareCutoffCompound
