module

public import ExcursionMellinCorrectorLimit
public import ExcursionMellinLogFactor
public import ExcursionResidualMellinDecompose

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace ExcursionMellinResidualLimit
open ExcursionPhysicalCorrector ExcursionPerpetuityAtRoot ExcursionTaylorBridge
open ExcursionActualRatioFactor ExcursionResidualMellinDecompose

theorem finite_depth_mellin {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hma : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ) (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))) (m : ℕ)
    {k : ℝ} (hlo : (m:ℝ) < k) (hhi : k < (m:ℝ)+1)
    (hkI : Integrable (fun x => (A 0 x)^k) μ) (hkMom : (∫ x, (A 0 x)^k ∂μ) = 1)
    {n : ℕ} (hn : 0 < n) :
    (∫ y in Ioi (0:ℝ), ∫ x, R μ (A 0) m 0 ((Q A n x)*y/(1+(partialSum A n x)*y))*y^(-1-k) ∂μ) =
     (∫ x, ExcursionIncrement.inc k (partialSum A (n+1) x-1) ∂μ) * (Real.pi/(k*Real.sin (Real.pi*k))) +
     ∑ j : Fin m, ExcursionResidualWord.coeff μ (A 0) m j *
       (∫ y in Ioi (0:ℝ), ∫ x, ExcursionMellinCorrectorLimit.term μ A m (j.val+1) n x y*y^(-1-k) ∂μ) := by
  have hk : 0 < k := (Nat.cast_nonneg m).trans_lt hlo
  have hs (j : Fin m) :
      Integrable (fun x => (A 0 x)^(j.val+1)) μ ∧ moments μ (A 0) j.val < 1 := by
    have hle : ((j.val+1:ℕ):ℝ) ≤ m := by exact_mod_cast j.isLt
    simpa only [Real.rpow_natCast,moments] using
      ExcursionStrictMoment.subroot (A 0) (hma 0) (ha 0) hnot (by positivity) (hle.trans_lt hlo) hkI hkMom
  let c (j : Fin m) := ExcursionResidualWord.coeff μ (A 0) m j
  let U (z : Ω × ℝ) := R μ (A 0) m 0 (Q A n z.1*z.2/(1+partialSum A n z.1*z.2))*z.2^(-1-k)
  let L (z : Ω × ℝ) := (ExcursionLogRemainderFTC.remainder m (partialSum A (n+1) z.1*z.2) -
        ExcursionLogRemainderFTC.remainder m (partialSum A n z.1*z.2))*z.2^(-1-k)
  let T (j : Fin m) (z : Ω × ℝ) :=
    ExcursionMellinCorrectorLimit.term μ A m (j.val+1) n z.1 z.2*z.2^(-1-k)
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have hL : Integrable L (μ.prod ν) :=
    ExcursionMellinLogFactor.log_remainder_diff_integrable μ A hma ha hi hd m hk hlo hhi hkI hkMom n
  have hT (j : Fin m) : Integrable (T j) (μ.prod ν) :=
    (ExcursionMellinCorrectorLimit.term_integral μ A hma ha hi hd hnot m (j.val+1)
      (Nat.succ_pos _) j.isLt hlo hhi hkI hkMom hn).1
  have hS (x : Ω) : partialSum A (n+1) x = partialSum A n x + Q A n x := by
    exact Finset.sum_range_succ (fun j => ∏ i ∈ Finset.range j, A i x) n
  have hU : U =ᵐ[μ.prod ν] fun z => L z + ∑ j : Fin m, c j*T j z := by
    have hZ : ∀ᵐ z : Ω × ℝ ∂(μ.prod ν), z.2 ∈ Ioi (0:ℝ) :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioi)).2 (ae_of_all _ (fun _ => ae_restrict_mem measurableSet_Ioi))
    filter_upwards [hZ] with z hz
    have hQ0 : 0 ≤ Q A n z.1 := Finset.prod_nonneg (fun i _ => ha i z.1)
    have hS0 := ExcursionMellinCorrectorLimit.S_pos A ha hn z.1
    change R μ (A 0) m 0 (Q A n z.1*z.2/(1+partialSum A n z.1*z.2))*z.2^(-1-k) = _
    rw [deterministic_remainder_split μ (A 0) m hlo hhi (fun j => (hs j).1)
      (fun j => (hs j).2.ne) hQ0 hS0 (le_of_lt hz), add_mul,Finset.sum_mul]
    dsimp only [L,T,c,logPart]
    rw [hS]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    unfold ratioPart ExcursionMellinCorrectorLimit.term moments
    rw [hS]
    ring
  have hSum : Integrable (fun z => ∑ j : Fin m, c j*T j z) (μ.prod ν) :=
    integrable_finsetSum _ (fun j _ => (hT j).const_mul _)
  have hUI : Integrable U (μ.prod ν) := (hL.add hSum).congr hU.symm
  have hLI : (∫ z, L z ∂μ.prod ν) =
     (∫ x, ExcursionIncrement.inc k (partialSum A (n+1) x-1) ∂μ) * (Real.pi/(k*Real.sin (Real.pi*k))) := by
    rw [integral_prod_symm L hL]
    simp only [L,sub_mul]
    exact ExcursionMellinLogFactor.log_remainder_difference μ A hma ha hi hd m hk hlo hhi hkI hkMom n
  change (∫ y, ∫ x, U (x,y) ∂μ ∂ν) = _
  rw [← integral_prod_symm U hUI, integral_congr_ae hU, integral_add hL hSum, hLI,
    integral_finsetSum _ (fun j _ => (hT j).const_mul _)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, integral_prod_symm (T j) (hT j)]

theorem depth_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hma : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ) (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))) (m : ℕ)
    {k : ℝ} (hlo : (m:ℝ) < k) (hhi : k < (m:ℝ)+1)
    (hkI : Integrable (fun x => (A 0 x)^k) μ) (hkMom : (∫ x, (A 0 x)^k ∂μ) = 1) :
    Tendsto (fun n => ∫ y in Ioi (0:ℝ), ∫ x,
      R μ (A 0) m 0 ((Q A n x)*y/(1+(partialSum A n x)*y))*y^(-1-k) ∂μ) atTop
      (𝓝 ((∫ x, ExcursionIncrement.inc k (perpetuity A x-1) ∂μ) *
        (Real.pi/(k*Real.sin (Real.pi*k))))) := by
  have hk := (Nat.cast_nonneg m).trans_lt hlo
  have hlog := (ExcursionSecondMellinFactor.critical_increment_tendsto μ A hma ha hi hd hnot
    hk hkI hkMom).mul_const (Real.pi/(k*Real.sin (Real.pi*k)))
  simp_rw [ExcursionSecondMellinFactor.critical_increment μ A hma ha hi hd hk hkI hkMom] at hlog
  have hRatio (j : Fin m) := (ExcursionMellinCorrectorLimit.term_tendsto μ A hma ha hi hd hnot
    m (j.val+1) (Nat.succ_pos _) j.isLt hlo hhi hkI hkMom).const_mul
      (ExcursionResidualWord.coeff μ (A 0) m j)
  have hTsum := tendsto_finsetSum Finset.univ (fun (j : Fin m) _ => hRatio j)
  simp only [mul_zero,Finset.sum_const_zero] at hTsum
  have h := hlog.add hTsum
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact (finite_depth_mellin μ A hma ha hi hd hnot m hlo hhi hkI hkMom hn).symm

end ExcursionMellinResidualLimit
end
