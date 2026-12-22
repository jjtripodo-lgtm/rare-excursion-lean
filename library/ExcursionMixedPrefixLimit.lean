module

public import ExcursionMixedPrefix
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ExcursionMixedPrefixLimit

local notation "Q" => fun (A : ℕ → _ → ℝ) n x => ∏ i ∈ Finset.range n, A i x
local notation "S" => fun (A : ℕ → _ → ℝ) n x => ∑ i ∈ Finset.range n, Q A i x

theorem moment_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ) (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    {j r : ℝ} (hj : 0 < j) (hr : 0 < r) {ρ : ℝ≥0∞} (hρ : ρ < 1)
    (hkMom : ∀ n, (∫⁻ x, ENNReal.ofReal ((A n x)^(j+r)) ∂μ) = 1)
    (hjMom : ∀ n, (∫⁻ x, ENNReal.ofReal ((A n x)^j) ∂μ) = ρ) :
    ∃ L : ℝ, Tendsto (fun n => ∫ x, (Q A n x)^j * (S A n x)^r ∂μ) atTop (𝓝 L) := by
  let V (B : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) : ℝ := (Q B n x)^j * (S B n x)^r
  let I (n : ℕ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (V A n x) ∂μ
  obtain ⟨K,hK,hIK⟩ := ExcursionMixedPrefix.bounded μ A hm ha hi hj hr hρ hkMom hjMom
  have hVm (B : ℕ → Ω → ℝ) (hB : ∀ i, Measurable (B i)) (n : ℕ) : Measurable (V B n) :=
    ((Finset.measurable_prod _ (fun i _ => hB i)).pow_const j).mul
      ((Finset.measurable_sum _ (fun a _ => Finset.measurable_prod _ (fun i _ => hB i))).pow_const r)
  have hVn (n : ℕ) (x : Ω) : 0 ≤ V A n x := mul_nonneg
    (Real.rpow_nonneg (Finset.prod_nonneg (fun i _ => ha i x)) j)
    (Real.rpow_nonneg (Finset.sum_nonneg (fun a _ => Finset.prod_nonneg (fun i _ => ha i x))) r)
  let B : ℕ → Ω → ℝ := fun i => A (i+1)
  have hB (i : ℕ) : Measurable (B i) := hm (i+1)
  have hshift (n : ℕ) : (∫⁻ x, ENNReal.ofReal (V B n x) ∂μ) = I n := by
    let extend (w : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then w ⟨i,h⟩ else 0
    let G (w : Fin n → ℝ) : ℝ≥0∞ := ENNReal.ofReal ((Q (fun i w => extend w i) n w)^j *
      (S (fun i w => extend w i) n w)^r)
    have hv (i : ℕ) : Measurable (fun w : Fin n → ℝ => extend w i) := by
      by_cases h : i < n
      · simpa [extend,h] using
          (measurable_pi_apply (⟨i,h⟩ : Fin n) : Measurable (fun w : Fin n → ℝ => w ⟨i,h⟩))
      · simp [extend,h]
    have hG : Measurable G :=
      (((Finset.measurable_prod _ (fun i _ => hv i)).pow_const j).mul
        ((Finset.measurable_sum _ (fun a _ => Finset.measurable_prod _ (fun i _ => hv i))).pow_const r)).ennreal_ofReal
    have hcom (C : ℕ → Ω → ℝ) (x : Ω) : G (fun i : Fin n => C i.val x) = ENNReal.ofReal (V C n x) := by
      dsimp only [G,V]
      have hQ (a : ℕ) (han : a ≤ n) : (∏ i ∈ Finset.range a, extend (fun i : Fin n => C i.val x) i) = Q C a x := by
        exact Finset.prod_congr rfl (fun i hii => by simp [extend, (Finset.mem_range.mp hii).trans_le han])
      rw [hQ n le_rfl]
      congr 3
      exact Finset.sum_congr rfl (fun i hii => hQ i (Finset.mem_range.mp hii).le)
    have hex (C : ℕ → Ω → ℝ) (hC : ∀ i, Measurable (C i)) (iC : iIndepFun C μ) :
        (∫⁻ x, ENNReal.ofReal (V C n x) ∂μ) =
          ∫⁻ y, G y ∂Measure.pi (fun i : Fin n => Measure.map (C i.val) μ) := by
      rw [← iIndepFun.map_fun_eq_pi_map (fun i : Fin n => (hC i).aemeasurable) (iC.precomp Fin.val_injective),
        lintegral_map hG (Measurable.of_eval (fun i : Fin n => hC i))]
      simp_rw [hcom]
    dsimp only [I]
    rw [hex B hB (hi.precomp (fun a b h => by omega)),hex A hm hi]
    simp only [B,hd]
  have hInd (n : ℕ) :
      IndepFun (fun x => ENNReal.ofReal ((A 0 x)^(j+r)))
        (fun x => ENNReal.ofReal (V B n x)) μ := by
    let L : Set ℕ := {0}
    let R : Set ℕ := {i | 0 < i}
    have hdis : Disjoint L R := by simp [L,R,Set.disjoint_singleton_left]
    let f (a : L → ℝ) := ENNReal.ofReal ((a ⟨0,by simp [L]⟩)^(j+r))
    let g (a : R → ℝ) := ENNReal.ofReal ((Q (fun i a => a ⟨i+1, Nat.zero_lt_succ i⟩) n a)^j *
      (S (fun i a => a ⟨i+1, Nat.zero_lt_succ i⟩) n a)^r)
    have hf : Measurable f := ((measurable_pi_apply _).pow_const _).ennreal_ofReal
    have h_eval (i : ℕ) : Measurable (fun a : R → ℝ => a ⟨i+1,Nat.zero_lt_succ i⟩) := measurable_pi_apply _
    have hg : Measurable g := (((Finset.measurable_prod _ (fun i _ => h_eval i)).pow_const j).mul
      ((Finset.measurable_sum _ (fun a _ => Finset.measurable_prod _ (fun i _ => h_eval i))).pow_const r)).ennreal_ofReal
    exact (iIndepFun.indepFun_set L R hdis hi hm).comp hf hg
  have hMono : Monotone I := by
    apply monotone_nat_of_le_succ
    intro n
    have hQ (x : Ω) : Q A (n+1) x = A 0 x * Q B n x := by
      dsimp only
      rw [Finset.prod_range_succ']
      exact mul_comm _ _
    have hS (x : Ω) : S A (n+1) x = 1 + A 0 x * S B n x := by
      dsimp only
      rw [Finset.sum_range_succ']
      simp only [Finset.prod_range_succ',Finset.prod_range_zero, B, mul_comm,add_comm,Finset.mul_sum]
    have hprod : (∫⁻ x, ENNReal.ofReal ((A 0 x)^(j+r)) * ENNReal.ofReal (V B n x) ∂μ) = I n := by
      have hF := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'
        (((hm 0).pow_const (j+r)).ennreal_ofReal.aemeasurable)
        ((hVm B hB n).ennreal_ofReal.aemeasurable) (hInd n)
      change (∫⁻ x, ENNReal.ofReal ((A 0 x)^(j+r)) * ENNReal.ofReal (V B n x) ∂μ) = _ at hF
      rw [hF,hkMom, one_mul, hshift]
    rw [← hprod]
    apply lintegral_mono
    intro x
    dsimp only [I]
    rw [show V A (n+1) x = (A 0 x * Q B n x)^j * (1 + A 0 x * S B n x)^r by
      exact congrArg₂ (· * ·) (congrArg (· ^ j) (hQ x)) (congrArg (· ^ r) (hS x))]
    have hQn : 0 ≤ Q B n x := Finset.prod_nonneg (fun i _ => ha (i+1) x)
    have hSn : 0 ≤ S B n x := Finset.sum_nonneg (fun a _ => Finset.prod_nonneg (fun i _ => ha (i+1) x))
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (ha 0 x) _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (A 0 x * Q B n x)^j * (A 0 x * S B n x)^r := by
        dsimp only [V]
        rw [Real.mul_rpow (ha 0 x) hQn, Real.mul_rpow (ha 0 x) hSn,
          Real.rpow_add_of_nonneg (ha 0 x) hj.le hr.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mul_nonneg (ha 0 x) hSn) (by linarith) hr.le)
        (Real.rpow_nonneg (mul_nonneg (ha 0 x) hQn) _)
  have hreal (n : ℕ) : (∫ x, V A n x ∂μ) = (I n).toReal := by
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all μ (hVn n))
      (hVm A hm n).aestronglyMeasurable
  change ∃ L : ℝ, Tendsto (fun n => ∫ x, V A n x ∂μ) atTop (𝓝 L)
  simp_rw [hreal]
  have htop (n : ℕ) : I n ≠ ⊤ := ((hIK n).trans_lt hK).ne
  have hmon : Monotone (fun n => (I n).toReal) := fun _ b h => ENNReal.toReal_mono (htop b) (hMono h)
  have hbounded : BddAbove (range (fun n => (I n).toReal)) := ⟨K.toReal,fun _ ⟨n,hn⟩ =>
    hn ▸ ENNReal.toReal_mono hK.ne (hIK n)⟩
  exact ⟨_, tendsto_atTop_ciSup hmon hbounded⟩

end ExcursionMixedPrefixLimit
end
