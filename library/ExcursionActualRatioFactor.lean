module

public import ExcursionRatioRemainder
public import ExcursionMixedPrefixLimit
public import ExcursionSecondMellinFactor
public import ExcursionResidualWord

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ExcursionActualRatioFactor
open ExcursionRatioRemainder ExcursionPerpetuityAtRoot

def Q {Ω : Type*} (A : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) := ∏ i ∈ Finset.range n, A i x

theorem iid_mixed_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hma : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ) (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (j : ℕ) {k : ℝ} (hj : 0 < j) (hjk : (j:ℝ) < k)
    (hkI : Integrable (fun x => (A 0 x)^k) μ) (hkMom : (∫ x, (A 0 x)^k ∂μ) = 1) :
    (∀ n, Integrable (fun x => (Q A n x)^j * (partialSum A n x)^(k-(j:ℝ))) μ) ∧
    (∃ L : ℝ, Tendsto (fun n => ∫ x, (Q A n x)^j * (partialSum A n x)^(k-(j:ℝ)) ∂μ)
      atTop (𝓝 L)) := by
  have hjr : 0 < (j:ℝ) := by exact_mod_cast hj
  have hk : 0 < k := hjr.trans hjk
  obtain ⟨hji,hjmu⟩ := ExcursionStrictMoment.subroot (A 0) (hma 0) (ha 0) hnot hjr hjk hkI hkMom
  let ρ := ENNReal.ofReal (∫ x, (A 0 x)^(j:ℝ) ∂μ)
  have hρ : ρ < 1 := by
    dsimp only [ρ]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (1:ℝ))).mpr hjmu
  have hOf (i : ℕ) (p : ℝ) (hp : 0 ≤ p) :
      (∫⁻ x, ENNReal.ofReal ((A i x)^p) ∂μ) = ∫⁻ x, ENNReal.ofReal ((A 0 x)^p) ∂μ := by
    let f : ℝ → ℝ≥0∞ := fun a => ENNReal.ofReal (a^p)
    have hf : Measurable f := (Real.continuous_rpow_const hp).measurable.ennreal_ofReal
    change (∫⁻ x, f (A i x) ∂μ) = ∫⁻ x, f (A 0 x) ∂μ
    rw [← lintegral_map hf (hma i), hd, lintegral_map hf (hma 0)]
  have hkE (i : ℕ) : (∫⁻ x, ENNReal.ofReal ((A i x)^((j:ℝ)+(k-j))) ∂μ) = 1 := by
    rw [show (j:ℝ)+(k-j) = k by ring, hOf i k hk.le,
      ← ofReal_integral_eq_lintegral_ofReal hkI (ae_of_all _ (fun x => Real.rpow_nonneg (ha 0 x) _)),
      hkMom,ENNReal.ofReal_one]
  have hjE (i : ℕ) : (∫⁻ x, ENNReal.ofReal ((A i x)^(j:ℝ)) ∂μ) = ρ := by
    rw [hOf i _ hjr.le,
      ← ofReal_integral_eq_lintegral_ofReal hji (ae_of_all _ (fun x => Real.rpow_nonneg (ha 0 x) _))]
  obtain ⟨C,hC,hB⟩ := ExcursionMixedPrefix.bounded μ A hma ha hi hjr (sub_pos.mpr hjk) hρ hkE hjE
  refine ⟨fun n => ?_,?_⟩
  · have mQ : Measurable (Q A n) := Finset.measurable_prod _ (fun i _ => hma i)
    have mS : Measurable (partialSum A n) := ExcursionAffine.measurable_partialSum A hma n
    have hnn (x : Ω) : 0 ≤ (Q A n x)^j * (partialSum A n x)^(k-(j:ℝ)) := mul_nonneg
      (pow_nonneg (Finset.prod_nonneg (fun i _ => ha i x)) _)
      (Real.rpow_nonneg (Finset.sum_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => ha j x))) _)
    refine ⟨((mQ.pow_const j).mul (mS.pow_const _)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)]
    simpa [Q,partialSum,Real.rpow_natCast] using (hB n).trans_lt hC
  · simpa [Q,partialSum,Real.rpow_natCast] using
      ExcursionMixedPrefixLimit.moment_tendsto μ A hma ha hi hd hjr (sub_pos.mpr hjk) hρ hkE hjE

def mixedRem {Ω : Type*} (A : ℕ → Ω → ℝ) (m j n : ℕ) (x : Ω) (y : ℝ) : ℝ :=
  (Q A n x / partialSum A n x)^j * rem m j (partialSum A n x*y)

theorem prefix_next_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hma : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ) (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (j : ℕ) {k : ℝ} (hk : 0 < k) (hjk : (j:ℝ) < k)
    (hkI : Integrable (fun x => (A 0 x)^k) μ) (hkMom : (∫ x, (A 0 x)^k ∂μ) = 1)
    (n : ℕ) : Integrable (fun x => (Q A n x)^j*(partialSum A (n+1) x)^(k-(j:ℝ))) μ := by
  apply (ExcursionSecondMellinFactor.prefix_integrable μ A hma ha hi hd hk hkI hkMom (n+1)).mono'
  · exact (((Finset.measurable_prod _ (fun _ _ => hma _)).pow_const j).mul
      ((ExcursionAffine.measurable_partialSum A hma (n+1)).pow_const (k-(j:ℝ)))).aestronglyMeasurable
  · apply ae_of_all
    intro x
    let q := Q A n x
    let s := partialSum A (n+1) x
    have hq : 0 ≤ q := Finset.prod_nonneg (fun _ _ => ha _ _)
    have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => ha _ _))
    have hqs : q ≤ s := by
      dsimp only [q,s,Q,partialSum]
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => ha _ _)))
    change ‖q^j*s^(k-(j:ℝ))‖ ≤ s^k
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hq _) (Real.rpow_nonneg hs _))]
    calc
      _ ≤ s^j*s^(k-(j:ℝ)) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hqs _)
        (Real.rpow_nonneg hs _)
      _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_add_of_nonneg hs (Nat.cast_nonneg j)
        (sub_nonneg.mpr hjk.le),show (j:ℝ)+(k-j)=k by ring]

theorem prefix_next_expect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hma : ∀ n, Measurable (A n))
    (hi : iIndepFun A μ) (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (n j : ℕ) (k : ℝ) :
    (∫ x, (A 0 x)^j ∂μ)*(∫ x, (Q A n x)^j*(partialSum A (n+1) x)^(k-(j:ℝ)) ∂μ) =
      ∫ x, (Q A (n+1) x)^j*(partialSum A (n+1) x)^(k-(j:ℝ)) ∂μ := by
  let V (x : Ω) := (Q A n x)^j*(partialSum A (n+1) x)^(k-(j:ℝ))
  let C (w : Fin n → ℝ) (i : ℕ) := ExcursionResidualWord.pref n w i
  let F (w : Fin n → ℝ) := (Q (fun i w => C w i) n w)^j *
    (partialSum (fun i w => C w i) (n+1) w)^(k-(j:ℝ))
  have hmC (i : ℕ) : Measurable (fun w : Fin n → ℝ => C w i) := by
    by_cases h : i < n
    · simpa [C,ExcursionResidualWord.pref,h] using
        (measurable_pi_apply (⟨i,h⟩ : Fin n) : Measurable (fun w : Fin n → ℝ => w ⟨i,h⟩))
    · simp [C,ExcursionResidualWord.pref,h]
  have hmF : Measurable F := ((Finset.measurable_prod _ (fun i _ => hmC i)).pow_const j).mul
    ((ExcursionAffine.measurable_partialSum _ hmC _).pow_const _)
  have hF : (fun x => F (fun i : Fin n => A i.val x)) = V := by
    funext x
    have hp (i : ℕ) (h : i ≤ n) :
        (∏ g ∈ Finset.range i, C (fun z : Fin n => A z.val x) g) = Q A i x := by
      exact Finset.prod_congr rfl (fun g hg => by simp [C,ExcursionResidualWord.pref,(Finset.mem_range.mp hg).trans_le h])
    dsimp only [F,V,partialSum]
    rw [show Q (fun i w => C w i) n (fun i : Fin n => A i.val x) = Q A n x from hp n le_rfl]
    congr 2
    exact Finset.sum_congr rfl (fun i hii => hp i (Nat.le_of_lt_succ (Finset.mem_range.mp hii)))
  have hInd := ExcursionResidualWord.fresh_indep_prefix μ A hma hi n F hmF
  rw [hF] at hInd
  have hVm : Measurable V := ((Finset.measurable_prod _ (fun _ _ => hma _)).pow_const j).mul
    ((ExcursionAffine.measurable_partialSum A hma _).pow_const _)
  have hm := (hInd.comp (measurable_id.pow_const j) measurable_id).integral_mul_eq_mul_integral
    ((hma n).pow_const j).aestronglyMeasurable hVm.aestronglyMeasurable
  change (∫ x, (A n x)^j*V x ∂μ) = (∫ x, (A n x)^j ∂μ)*(∫ x, V x ∂μ) at hm
  have he : (∫ x, (A n x)^j ∂μ) = ∫ x, (A 0 x)^j ∂μ := by
    let f : ℝ → ℝ := fun x => x^j
    have hf : Measurable f := measurable_id.pow_const j
    change (∫ x, f (A n x) ∂μ) = ∫ x, f (A 0 x) ∂μ
    rw [← integral_map (hma n).aemeasurable hf.aestronglyMeasurable,hd,
      integral_map (hma 0).aemeasurable hf.aestronglyMeasurable]
  rw [he] at hm
  rw [← hm]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (A n x)^j * V x = (Q A (n+1) x)^j*(partialSum A (n+1) x)^(k-(j:ℝ))
  have hp : Q A (n+1) x = A n x * Q A n x := by
    unfold Q
    rw [Finset.prod_range_succ,mul_comm]
  rw [hp,mul_pow]
  unfold V
  ring

end ExcursionActualRatioFactor
end
