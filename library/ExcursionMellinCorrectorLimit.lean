module

public import ExcursionMellinRatioFactor
public import ExcursionActualRatioFactor

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ExcursionMellinCorrectorLimit
open ExcursionRatioRemainder ExcursionPerpetuityAtRoot ExcursionActualRatioFactor

def term {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Ω → ℝ)
    (m j n : ℕ) (x : Ω) (y : ℝ) : ℝ :=
  (∫ ω, (A 0 ω)^j ∂μ)*((Q A n x/partialSum A (n+1) x)^j * rem m j (partialSum A (n+1) x*y)) -
    (Q A n x/partialSum A n x)^j * rem m j (partialSum A n x*y)

theorem S_pos {Ω : Type*} (A : ℕ → Ω → ℝ) (ha : ∀ i x, 0 ≤ A i x)
    {n : ℕ} (hn : 0 < n) (x : Ω) : 0 < partialSum A n x := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold partialSum
  rw [Finset.sum_range_succ']
  simp only [Finset.prod_range_zero]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => ha _ _)))
    zero_lt_one

theorem term_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ) (hma : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ) (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (m j : ℕ) {k : ℝ} (hj : 0 < j) (hjm : j ≤ m) (hlo : (m:ℝ) < k) (hhi : k < (m:ℝ)+1)
    (hkI : Integrable (fun x => (A 0 x)^k) μ) (hkMom : (∫ x, (A 0 x)^k ∂μ) = 1)
    {n : ℕ} (hn : 0 < n) :
    Integrable (fun z : Ω × ℝ => term μ A m j n z.1 z.2*z.2^(-1-k))
      (μ.prod (volume.restrict (Ioi (0:ℝ)))) ∧
    (∫ y in Ioi (0:ℝ), ∫ x, term μ A m j n x y*y^(-1-k) ∂μ) =
      ((∫ x, (Q A (n+1) x)^j*(partialSum A (n+1) x)^(k-(j:ℝ)) ∂μ) -
       (∫ x, (Q A n x)^j*(partialSum A n x)^(k-(j:ℝ)) ∂μ)) *
        (∫ y in Ioi (0:ℝ), rem m j y*y^(-1-k)) := by
  have hjk : (j:ℝ) < k := (by exact_mod_cast hjm : (j:ℝ) ≤ (m:ℝ)).trans_lt hlo
  have hk : 0 < k := (Nat.cast_nonneg m).trans_lt hlo
  have hI := (iid_mixed_moment μ A hma ha hi hd hnot j hj hjk hkI hkMom).1 n
  have hI' := prefix_next_integrable μ A hma ha hi hd j hk hjk hkI hkMom n
  have mQ : Measurable (Q A n) := Finset.measurable_prod _ (fun _ _ => hma _)
  have mS (d : ℕ) : Measurable (partialSum A d) := ExcursionAffine.measurable_partialSum A hma d
  have hQ (x : Ω) : 0 ≤ Q A n x := Finset.prod_nonneg (fun _ _ => ha _ _)
  let G (d : ℕ) (z : Ω × ℝ) :=
    ((Q A n z.1 / partialSum A d z.1)^j * rem m j (partialSum A d z.1*z.2))*z.2^(-1-k)
  have he (d : ℕ) (hd : 0 < d) (hdI : Integrable (fun x => (Q A n x)^j*(partialSum A d x)^(k-(j:ℝ))) μ) :
      Integrable (G d) (μ.prod (volume.restrict (Ioi (0:ℝ)))) ∧
      (∫ y in Ioi (0:ℝ), ∫ x, G d (x,y) ∂μ) =
       (∫ x, (Q A n x)^j * (partialSum A d x)^(k-(j:ℝ)) ∂μ) *
          (∫ y in Ioi (0:ℝ), rem m j y*y^(-1-k)) :=
    ExcursionMellinRatioFactor.ratio_expect μ (Q A n) (partialSum A d) mQ (mS d) hQ (S_pos A ha hd)
      m j hlo hhi hdI
  have h0 := he n hn hI
  have h1 := he (n+1) (Nat.succ_pos n) hI'
  let M := ∫ x, (A 0 x)^j ∂μ
  let J (z : Ω × ℝ) := term μ A m j n z.1 z.2*z.2^(-1-k)
  have hJ (z : Ω × ℝ) : J z = M * G (n+1) z - G n z := by
    unfold J G term M
    ring
  have JI : Integrable J (μ.prod (volume.restrict (Ioi (0:ℝ)))) := by
    apply ((h1.1.const_mul M).sub h0.1).congr
    exact ae_of_all _ (fun z => (hJ z).symm)
  refine ⟨JI,?_⟩
  change (∫ y in Ioi (0:ℝ), ∫ x, J (x,y) ∂μ) = _
  have hs (d : ℕ) (hh : Integrable (G d) (μ.prod (volume.restrict (Ioi (0:ℝ))))) :
      ∫ y in Ioi (0:ℝ), ∫ x, G d (x,y) ∂μ = ∫ z, G d z ∂μ.prod (volume.restrict (Ioi (0:ℝ))) :=
    (integral_prod_symm (G d) hh).symm
  rw [← integral_prod_symm J JI,
    integral_congr_ae (ae_of_all _ hJ),integral_sub (h1.1.const_mul M) h0.1,
    integral_const_mul,← hs (n+1) h1.1,← hs n h0.1,h1.2,h0.2,← mul_assoc,← sub_mul]
  congr 2
  exact prefix_next_expect μ A hma hi hd n j k

theorem term_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ) (hma : ∀ n, Measurable (A n)) (ha : ∀ n x, 0 ≤ A n x)
    (hi : iIndepFun A μ) (hd : ∀ n, Measure.map (A n) μ = Measure.map (A 0) μ)
    (hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
    (m j : ℕ) {k : ℝ} (hj : 0 < j) (hjm : j ≤ m) (hlo : (m:ℝ) < k) (hhi : k < (m:ℝ)+1)
    (hkI : Integrable (fun x => (A 0 x)^k) μ) (hkMom : (∫ x, (A 0 x)^k ∂μ) = 1) :
    Tendsto (fun n => ∫ y in Ioi (0:ℝ), ∫ x, term μ A m j n x y*y^(-1-k) ∂μ) atTop (𝓝 0) := by
  have hjk : (j:ℝ) < k := (by exact_mod_cast hjm : (j:ℝ) ≤ (m:ℝ)).trans_lt hlo
  obtain ⟨L,hL⟩ := (iid_mixed_moment μ A hma ha hi hd hnot j hj hjk hkI hkMom).2
  have h := ((hL.comp (tendsto_add_atTop_nat 1)).sub hL).mul_const
    (∫ y in Ioi (0:ℝ), rem m j y*y^(-1-k))
  rw [sub_self,zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact (term_integral μ A hma ha hi hd hnot m j hj hjm hlo hhi hkI hkMom hn).2.symm

end ExcursionMellinCorrectorLimit
end
