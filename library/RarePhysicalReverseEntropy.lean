module

public import RareRawEntropyBridge
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace RareRawStationaryJoin
open RareRawRN RarePhysicalMultiplier RareStationaryAverage
variable {Y : Type*} [MeasurableSpace Y]

theorem prefix_geometric_bound (r : ℝ≥0∞) (n : ℕ) :
    (∑ j ∈ Finset.range n, r^j) ≤ (1-r)⁻¹ := by
  rw [← ENNReal.tsum_geometric, tsum_eq_iSup_sum]
  exact le_iSup (fun s : Finset ℕ => ∑ j ∈ s, r^j) (Finset.range n)

theorem ofReal_integral_package {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hf : Measurable f) (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ∞) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal := by
  constructor
  · exact ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).2 hfin.lt_top⟩
  · rw [← integral_toReal hf.ennreal_ofReal.aemeasurable
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    exact integral_congr_ae (hn.mono (fun x hx => by simp [ENNReal.toReal_ofReal hx]))

/-- Reverse relative entropy per raw observation equals the negative scalar normalizer
minus the actual stationary Lyapunov rate. No hidden labels are used. -/
theorem actual_reverse_entropy_rate {Ω : Type*} [MeasurableSpace Ω]
    (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hAC : ν ≪ μ)
    {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (haq : a ≤ q) (hsub : a + q < 1)
    (B : ℕ → Ω → ℝ) (hBm : ∀ j, Measurable (B j)) (hBn : ∀ j ω, 0 ≤ B j ω)
    (hi : iIndepFun B ν₀)
    (hd : ∀ j, Measure.map (B j) ν₀ = Measure.map (multiplier a q μ ν) μ) :
    Tendsto (fun n : ℕ =>
      let Q := nullWord μ n
      let P := observedWord (transition a q) μ ν (stationary a q) n
      (∫ w, -Real.log ((P.rnDeriv Q w).toReal) ∂Q)/(n:ℝ))
      atTop (𝓝 (-Real.log (1-a) -
        ExcursionPhysicalLambda.stationaryRate ν₀ B (RareRawHMM.parameter a q))) := by
  let t := RareRawHMM.parameter a q
  let A := multiplier a q μ ν
  let x := a/(1-a)
  let K := (1-a)/(1-q)
  let c := Real.log ((1-q)/(1-q+a))
  let r := ENNReal.ofReal (q/(1-a))
  let V : Ω → ℝ := fun w => ExcursionNonlinearStationary.limit t (fun j => B (j+1) w)
  let ρ := Measure.map V ν₀
  have ha1 : a < 1 := by linarith
  have hq1 : q < 1 := by linarith
  have ht : t ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg hq.le (by linarith))
    · apply (div_le_iff₀ (mul_pos hq (sub_pos.mpr ha1))).2
      linarith
  have hx : 0 ≤ x := div_nonneg ha (by linarith)
  have hK : 0 ≤ K := div_nonneg (by linarith) (by linarith)
  have hr : r < 1 := ENNReal.ofReal_lt_one.mpr
    ((div_lt_one (sub_pos.mpr ha1)).2 (by linarith))
  have hcap : (1-r)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (fun he => (not_le_of_gt hr) (tsub_eq_zero_iff_le.mp he))
  have hAm := multiplier_measurable a q μ ν
  have hAn := multiplier_nonnegative a q μ ν ha1 hq.le
  have hAmean := multiplier_mean a q μ ν hAC ha1 hq.le
  have hmV : Measurable V := ExcursionNonlinearStationary.limit_measurable ht
    (fun j => B (j+1)) (fun j => hBm (j+1)) (fun j w => hBn (j+1) w)
  have hnV (w) : 0 ≤ V w :=
    ExcursionNonlinearStationary.limit_nonneg ht _ (fun j => hBn (j+1) w)
  have hbV (w) : V w ≤ B 1 w :=
    le_of_tendsto (ExcursionNonlinearStationary.pull_tendsto ht _ (fun j => hBn (j+1) w))
      (.of_forall (fun j => ExcursionNonlinearStationary.pull_le_head ht j _ (fun i => hBn (i+1) w)))
  let _ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hmV.aemeasurable).mpr inferInstance
  have hnρ : ∀ᵐ y ∂ρ, 0 ≤ y := (ae_map_iff hmV.aemeasurable measurableSet_Ici).2
    (.of_forall hnV)
  have hstat : Measure.map (stepWord A t) (ρ.prod μ) = ρ :=
    actualStationaryWord ν₀ μ A hAm B hBm hBn hi hd ht
  have hbρ : (∫⁻ y, ENNReal.ofReal y ∂ρ) ≤ r := by
    dsimp [ρ]
    rw [lintegral_map ENNReal.measurable_ofReal hmV]
    refine (lintegral_mono (fun w => ENNReal.ofReal_le_ofReal (hbV w))).trans_eq ?_
    rw [← lintegral_map ENNReal.measurable_ofReal (hBm 1), hd 1,
      lintegral_map ENNReal.measurable_ofReal hAm]
    exact hAmean
  have hfρ : (∫⁻ y, logWord y ∂ρ) ≠ ∞ := by
    apply ne_top_of_le_ne_top (ne_top_of_lt hr)
    refine (lintegral_mono_ae ?_).trans hbρ
    filter_upwards [hnρ] with y hy
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1+y)])
  let E := ∫⁻ y, ENNReal.ofReal |x-y| ∂ρ
  have hE : E ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,(ne_top_of_lt hr)⟩)
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal x + ENNReal.ofReal y ∂ρ := by
        apply lintegral_mono_ae
        filter_upwards [hnρ] with y hy
        rw [← ENNReal.ofReal_add hx hy]
        apply ENNReal.ofReal_le_ofReal
        rw [abs_le]
        constructor <;> linarith
      _ ≤ _ := by rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
                  exact add_le_add_right hbρ _
  let G := (1-r)⁻¹ * E
  have hG : G ≠ ∞ := ENNReal.mul_ne_top hcap hE
  let C := ENNReal.ofReal K * (ENNReal.ofReal t * (r * (1-r)⁻¹) + ENNReal.ofReal x)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ne_top_of_lt hr) hcap), ENNReal.ofReal_ne_top⟩)
  let ℓ := ExcursionPhysicalLambda.stationaryRate ν₀ B t
  have hℓ : (∫⁻ y, logWord y ∂ρ).toReal = ℓ := by
    change (∫⁻ y : ℝ, ENNReal.ofReal (Real.log (1+y)) ∂ρ).toReal = ℓ
    rw [← (ofReal_integral_package ρ (fun y : ℝ => Real.log (1+y))
       ((measurable_const.add measurable_id).log)
       (hnρ.mono (fun y hy => Real.log_nonneg (by linarith))) hfρ).2]
    exact integral_map hmV.aemeasurable ((measurable_const.add measurable_id).log.aestronglyMeasurable)
  let U (n : ℕ) (w : Word Y n) :=
    RareRawForced.runLog a q x (ratios (fun y => (ν.rnDeriv μ y).toReal) n w)
  let T (n : ℕ) (w : Word Y n) := Real.log (1+K*terminalWord A t n (x,w))
  let R (n : ℕ) := ∫ w, U n w ∂nullWord μ n
  let S (n : ℕ) := ∫ w, T n w ∂nullWord μ n
  have endpoints (n : ℕ) : Integrable (U n) (nullWord μ n) ∧ Integrable (T n) (nullWord μ n) ∧
      |R n - (n:ℝ)*ℓ| ≤ G.toReal ∧ 0 ≤ S n ∧ S n ≤ C.toReal := by
    have hQ := null_probability μ n
    let H := ∫⁻ w, ENNReal.ofReal (U n w) ∂nullWord μ n
    let Z := (n : ℝ≥0∞) * ∫⁻ y, logWord y ∂ρ
    have hZ : Z ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hfρ
    have hUn (w : Word Y n) : 0 ≤ U n w := raw_runLog_nonneg a q μ ν ha1 hq.le x hx ht.1 w
    have heU (w : Word Y n) :
        traj (stepWord A t) logWord n (x,w) = ENNReal.ofReal (U n w) :=
      traj_eq_raw a q μ ν ha1 hq.le x hx ht.1 w
    have hmU : Measurable (U n) := by
      have hm := (traj_measurable (stepWord_measurable hAm t) logWord_measurable n).comp
        (Measurable.prodMk (measurable_const : Measurable (fun _ : Word Y n => x)) measurable_id)
      have he : (fun w : Word Y n => (traj (stepWord A t) logWord n (x,w)).toReal) = U n := by
        funext w
        rw [heU w, ENNReal.toReal_ofReal (hUn w)]
      rw [← he]
      exact hm.ennreal_toReal
    have hH : H = meanTraj μ (stepWord A t) logWord n x := by
      simp only [H,meanTraj,heU]
    have hG₀ : (∑ j ∈ Finset.range n, r^j)*E ≤ G :=
      mul_le_mul_left (prefix_geometric_bound r n) _
    have hsand := stationary_log_sandwich μ ρ hnρ A hAm hAn r hAmean ht.1 ht.2 hx hstat n
    have hs : H ≤ Z + G ∧ Z ≤ H + G := by
      rw [hH]
      exact ⟨hsand.1.trans (add_le_add_right hG₀ _),hsand.2.trans (add_le_add_right hG₀ _)⟩
    have hHf := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hZ,hG⟩) hs.1
    have hUI := ofReal_integral_package (nullWord μ n) (U n) hmU (.of_forall hUn) hHf
    have hZr : Z.toReal = (n:ℝ)*ℓ := by simp [Z, hℓ]
    have hR : |R n - (n:ℝ)*ℓ| ≤ G.toReal := by
      change |(∫ w, U n w ∂nullWord μ n) - (n:ℝ)*ℓ| ≤ _
      rw [hUI.2, ← hZr, abs_le]
      have h₁ := (ENNReal.toReal_le_toReal hHf (ENNReal.add_ne_top.mpr ⟨hZ,hG⟩)).2 hs.1
      have h₂ := (ENNReal.toReal_le_toReal hZ (ENNReal.add_ne_top.mpr ⟨hHf,hG⟩)).2 hs.2
      rw [ENNReal.toReal_add hZ hG] at h₁
      rw [ENNReal.toReal_add hHf hG] at h₂
      constructor <;> linarith
    have hTm : Measurable (T n) := (measurable_const.add (measurable_const.mul
      ((terminalWord_measurable A hAm t n).comp
        (Measurable.prodMk (measurable_const : Measurable (fun _ : Word Y n => x))
          measurable_id)))).log
    have hTn (w : Word Y n) : 0 ≤ T n w := by
      exact Real.log_nonneg (by
        nlinarith [mul_nonneg hK (terminalWord_nonneg A hAn ht.1 n x hx w)])
    have hT := terminalWord_log_mean μ A hAm hAn r hAmean ht.1 n x hx K hK
    have hpw : r^n ≤ 1 := pow_le_one₀ zero_le hr.le
    have hTC : (∫⁻ w, ENNReal.ofReal (T n w) ∂nullWord μ n) ≤ C := by
      refine hT.trans ?_
      rw [D_const]
      apply mul_le_mul_right
      exact add_le_add
        (mul_le_mul_right (mul_le_mul_right (prefix_geometric_bound r n) _) _)
        (by simpa using mul_le_mul_left hpw (ENNReal.ofReal x))
    have hTI := ofReal_integral_package (nullWord μ n) (T n) hTm
      (.of_forall hTn) (ne_top_of_le_ne_top hC hTC)
    refine ⟨hUI.1,hTI.1,hR,integral_nonneg hTn,?_⟩
    change (∫ w, T n w ∂nullWord μ n) ≤ _
    rw [hTI.2]
    exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hC hTC) hC).2 hTC
  have hconv := deterministic_log_summability (R := R) (S := S) c
    (Real.log (1-a)) ℓ G.toReal C.toReal (fun n => (endpoints n).2.2.1)
    (fun n => (endpoints n).2.2.2)
  convert hconv using 1
  funext n
  have hQ := null_probability μ n
  dsimp only
  rw [RareRawForced.integrated_forced_raw a q μ ν hAC n ha ha1 hq hq1]
  have hh (w : Word Y n) :
    Real.log (1+(1-a)*RareRawForced.terminalOdds a q (a/(1-a))
        (ratios (fun y => (ν.rnDeriv μ y).toReal) n w)/(1-q)) = T n w := by
    dsimp [T,K]
    rw [terminalWord_eq_raw a q μ ν ha1]
    congr 1
    ring
  simp_rw [hh]
  change (∫ w, -(c+(n:ℝ)*Real.log (1-a)+U n w+T n w) ∂nullWord μ n) / _ = _
  have houter := integral_add
    ((integrable_const (c+(n:ℝ)*Real.log (1-a))).add (endpoints n).1) (endpoints n).2.1
  have hinner := integral_add (integrable_const (c+(n:ℝ)*Real.log (1-a))) (endpoints n).1
  simp only [Pi.add_apply] at houter hinner
  rw [integral_neg, houter, hinner]
  simp [R,S]

end RareRawStationaryJoin
