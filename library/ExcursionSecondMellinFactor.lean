module

public import ExcursionMixedPrefix
public import ExcursionAffineDistribution

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ExcursionSecondMellinFactor
open ExcursionPerpetuityAtRoot

theorem prefix_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ) (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    {k : ℝ} (hk : 0 < k) (hkI : Integrable (fun x => (A 0 x)^k) μ)
    (hkMom : (∫ x, (A 0 x)^k ∂μ) = 1) (n : ℕ) :
    Integrable (fun x => (partialSum A n x)^k) μ := by
  let Q (i : ℕ) (x : Ω) := ∏ a ∈ Finset.range i, A a x
  have mQ (i : ℕ) : Measurable (Q i) := Finset.measurable_prod _ (fun a _ => hm a)
  have nQ (i : ℕ) (x : Ω) : 0 ≤ Q i x := Finset.prod_nonneg (fun a _ => ha a x)
  have hOf (i : ℕ) (p : ℝ) (hp : 0 ≤ p) :
      (∫⁻ x, ENNReal.ofReal ((A i x)^p) ∂μ) = ∫⁻ x, ENNReal.ofReal ((A 0 x)^p) ∂μ := by
    let f : ℝ → ℝ≥0∞ := fun a => ENNReal.ofReal (a^p)
    have hf : Measurable f := (Real.continuous_rpow_const hp).measurable.ennreal_ofReal
    change (∫⁻ x, f (A i x) ∂μ) = ∫⁻ x, f (A 0 x) ∂μ
    rw [← lintegral_map hf (hm i), hd, lintegral_map hf (hm 0)]
  have hkE (i : ℕ) : (∫⁻ x, ENNReal.ofReal ((A i x)^k) ∂μ) = 1 := by
    rw [hOf i k hk.le,
      ← ofReal_integral_eq_lintegral_ofReal hkI (ae_of_all _ (fun x => Real.rpow_nonneg (ha 0 x) _)),
      hkMom,ENNReal.ofReal_one]
  have hQi (i : ℕ) : Integrable (fun x => (Q i x)^k) μ := by
    refine ⟨((mQ i).pow_const k).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ (fun x => Real.rpow_nonneg (nQ i x) _))]
    have h := ExcursionMixedPrefix.mixed_moment μ A hm ha hi (half_pos hk) (half_pos hk)
      (∫⁻ x, ENNReal.ofReal ((A 0 x)^(k/2)) ∂μ)
      (fun n => by simpa only [add_halves] using hkE n) (fun n => hOf n _ (half_pos hk).le)
      (Nat.le_refl i)
    change (∫⁻ x, ENNReal.ofReal ((Q i x)^(k/2)*(Q i x)^(k/2)) ∂μ) = _ at h
    simp_rw [← Real.rpow_add_of_nonneg (nQ i _) (half_pos hk).le (half_pos hk).le, add_halves] at h
    rw [h,Nat.sub_self,pow_zero]
    exact ENNReal.one_lt_top
  have hS (s : Finset ℕ) : Integrable (fun x => (∑ i ∈ s, Q i x)^k) μ := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [Real.zero_rpow hk.ne']
    | @insert a s hn ih =>
      simp only [Finset.sum_insert hn]
      have hmeas : Measurable (fun x => ∑ i ∈ s, Q i x) := Finset.measurable_sum _ (fun i _ => mQ i)
      refine (((hQi a).add ih).const_mul (2^k)).mono'
        (((mQ a).add hmeas).pow_const k).aestronglyMeasurable (ae_of_all _ (fun x => ?_))
      let U := Q a x
      let V := ∑ i ∈ s, Q i x
      have hU : 0 ≤ U := nQ a x
      have hV : 0 ≤ V := Finset.sum_nonneg (fun i _ => nQ i x)
      change ‖(U+V)^k‖ ≤ 2^k*(U^k+V^k)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg hU hV) _)]
      rcases le_total U V with huv | hvu
      · calc
          _ ≤ (2*V)^k := Real.rpow_le_rpow (add_nonneg hU hV) (by linarith) hk.le
          _ ≤ _ := by
            rw [Real.mul_rpow (by norm_num) hV]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hU _)) (by positivity)
      · calc
          _ ≤ (2*U)^k := Real.rpow_le_rpow (add_nonneg hU hV) (by linarith) hk.le
          _ ≤ _ := by
            rw [Real.mul_rpow (by norm_num) hU]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hV _)) (by positivity)
  exact hS (Finset.range n)

theorem critical_increment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ) (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    {k : ℝ} (hk : 0 < k) (hkI : Integrable (fun x => (A 0 x)^k) μ)
    (hkMom : (∫ x, (A 0 x)^k ∂μ) = 1) (n : ℕ) :
    (∫ x, (partialSum A (n+1) x)^k ∂μ) - (∫ x, (partialSum A n x)^k ∂μ) =
      ∫ x, ExcursionIncrement.inc k (partialSum A (n+1) x-1) ∂μ := by
  let B : ℕ → Ω → ℝ := fun i => A (i+1)
  let U := partialSum B n
  have hU : Measurable U := ExcursionAffine.measurable_partialSum B (fun i => hm (i+1)) n
  have hUn (x : Ω) : 0 ≤ U x := Finset.sum_nonneg (fun a _ => Finset.prod_nonneg (fun i _ => ha (i+1) x))
  have hSn (x : Ω) : 0 ≤ partialSum A n x :=
    Finset.sum_nonneg (fun a _ => Finset.prod_nonneg (fun i _ => ha i x))
  have he (x : Ω) : partialSum A (n+1) x = 1 + A 0 x * U x := by
    unfold U partialSum
    rw [Finset.sum_range_succ']
    simp only [Finset.prod_range_succ', Finset.prod_range_zero, ← Finset.mul_sum, B, add_comm, mul_comm]
  have hmap : Measure.map U μ = Measure.map (partialSum A n) μ :=
    ExcursionAffine.partialSum_map_eq_of_same_marginals B A (fun i => hm (i+1)) hm
      (hi.precomp (fun a b h => by omega)) hi (fun i => (hd (i+1)).trans (hd i).symm) n
  have hiab : IndepFun (A 0) U μ := by
    let L : Set ℕ := {0}
    let R : Set ℕ := {i | 0 < i}
    have disj : Disjoint L R := by simp [L,R,Set.disjoint_singleton_left]
    let f : (L → ℝ) → ℝ := fun a => a ⟨0,by simp [L]⟩
    let g (a : R → ℝ) : ℝ := partialSum (fun i a => a ⟨i+1,Nat.zero_lt_succ i⟩) n a
    have hf : Measurable f := measurable_pi_apply _
    have hg : Measurable g := ExcursionAffine.measurable_partialSum _ (fun i => measurable_pi_apply _) n
    exact (iIndepFun.indepFun_set L R disj hi hm).comp hf hg
  have hprod : Integrable (fun x => (A 0 x * U x)^k) μ := by
    apply (prefix_integrable μ A hm ha hi hd hk hkI hkMom (n+1)).mono'
      ((((hm 0).mul hU).pow_const k).aestronglyMeasurable)
    refine ae_of_all _ (fun x => ?_)
    change ‖(A 0 x * U x)^k‖ ≤ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (ha 0 x) (hUn x)) _),he]
    exact Real.rpow_le_rpow (mul_nonneg (ha 0 x) (hUn x)) (by linarith) hk.le
  have hInt : (∫ x, (A 0 x * U x)^k ∂μ) = ∫ x, (partialSum A n x)^k ∂μ := by
    simp_rw [Real.mul_rpow (ha 0 _) (hUn _)]
    let f : ℝ → ℝ := fun y => y^k
    have mf : Measurable f := (Real.continuous_rpow_const hk.le).measurable
    have hh := (hiab.comp mf mf).integral_mul_eq_mul_integral
      (mf.comp (hm 0)).aestronglyMeasurable (mf.comp hU).aestronglyMeasurable
    change (∫ x, f (A 0 x) * f (U x) ∂μ) = (∫ x, f (A 0 x) ∂μ) * ∫ x, f (U x) ∂μ at hh
    change (∫ x, f (A 0 x) * f (U x) ∂μ) = ∫ x, f (partialSum A n x) ∂μ
    rw [hh,show (∫ x, f (A 0 x) ∂μ) = 1 from hkMom,one_mul,
      ← integral_map hU.aemeasurable mf.aestronglyMeasurable,hmap,
      integral_map (ExcursionAffine.measurable_partialSum A hm n).aemeasurable mf.aestronglyMeasurable]
  rw [← hInt, ← integral_sub (prefix_integrable μ A hm ha hi hd hk hkI hkMom (n+1)) hprod]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [ExcursionIncrement.inc,he,show 1 + A 0 x * U x - 1 = A 0 x * U x by ring]

theorem critical_increment_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ) (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    {k : ℝ} (hk : 0 < k) (hkI : Integrable (fun x => (A 0 x)^k) μ)
    (hkMom : (∫ x, (A 0 x)^k ∂μ) = 1) :
    Tendsto (fun n => (∫ x, (partialSum A (n+1) x)^k ∂μ) - (∫ x, (partialSum A n x)^k ∂μ))
      atTop (𝓝 (∫ x, ExcursionIncrement.inc k (perpetuity A x - 1) ∂μ)) := by
  simp_rw [critical_increment μ A hm ha hi hd hk hkI hkMom]
  rcases le_or_gt k 1 with h | h
  · exact subcritical_increment_limit_from_root A hm ha hi hd hnot hk h hkI hkMom
  · exact supercritical_increment_limit_from_root A hm ha hi hd hnot h hkI hkMom

end ExcursionSecondMellinFactor
end
