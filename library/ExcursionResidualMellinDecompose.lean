module

public import ExcursionResidualWord
public import ExcursionVanishingPolynomial
public import ExcursionMellinLogFactor
public import ExcursionRatioRemainder

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
noncomputable section

namespace ExcursionResidualMellinDecompose
open ExcursionResidualWord ExcursionPhysicalCorrector ExcursionUniformRemainder ExcursionTaylorBridge

def logCoeff (k : ℕ) : ℝ := if k = 0 then 0 else (-1)^(k-1)/(k:ℝ)

theorem log_poly_expansion (n : ℕ) (s y : ℝ) :
    ExcursionLogRemainderFTC.polynomial (s*y) n =
      ∑ k ∈ Finset.range (n+1), (logCoeff k * s^k)*y^k := by
  induction n with
  | zero => simp [ExcursionLogRemainderFTC.polynomial,logCoeff]
  | succ n ih =>
    rw [ExcursionLogRemainderFTC.polynomial,ih]
    symm
    rw [Finset.sum_range_succ]
    congr 1
    rw [logCoeff,ite_eq_right (by omega : n+1 ≠ 0),Nat.add_sub_cancel,mul_pow]
    ring

def logPart (n : ℕ) (q s y : ℝ) :=
  ExcursionLogRemainderFTC.remainder n ((s+q)*y) - ExcursionLogRemainderFTC.remainder n (s*y)

def ratioPart (n j : ℕ) (M q s y : ℝ) :=
  M*(q/(s+q))^j*ExcursionRatioRemainder.rem n j ((s+q)*y) -
    (q/s)^j*ExcursionRatioRemainder.rem n j (s*y)

theorem raw_split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    {q s y : ℝ} (hq : 0 ≤ q) (hs : 0 < s) (hy : 0 ≤ y) :
    R μ A n 0 (q*y/(1+s*y)) =
      (Real.log (1+(s+q)*y)-Real.log (1+s*y)) +
      ∑ j : Fin n, coeff μ A n j *
        (moments μ A j.val*(q/(s+q))^(j.val+1)*ExcursionRatioRemainder.ratio (j.val+1) ((s+q)*y) -
          (q/s)^(j.val+1)*ExcursionRatioRemainder.ratio (j.val+1) (s*y)) := by
  let V := q*y/(1+s*y)
  have hd : 0 < 1+s*y := by positivity
  have hs' : 0 < s+q := hs.trans_le (le_add_of_nonneg_right hq)
  have hd' : 0 < 1+(s+q)*y := by positivity
  have he : 1+V = (1+(s+q)*y)/(1+s*y) := by
    dsimp [V]
    field_simp [hd.ne']
    ring
  have hf : V/(1+V) = (q/(s+q))*(((s+q)*y)/(1+(s+q)*y)) := by
    rw [he]
    dsimp [V]
    field_simp [hd.ne',hd'.ne',hs'.ne']
  have hg : V = (q/s)*(s*y/(1+s*y)) := by
    dsimp [V]
    field_simp [hd.ne',hs.ne']
  change R μ A n 0 V = _
  rw [original_rational_form μ A n hA,ExcursionAnalyticB.physical_B_zero μ A n hA,
    sub_zero,he,Real.log_div hd'.ne' hd.ne']
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [zero_add,neg_zero]
  rw [neg_div, ← he]
  simp only [ExcursionRatioRemainder.ratio, coeff]
  rw [neg_eq_neg_one_mul (V/(1+V)),neg_eq_neg_one_mul V,hf,hg]
  simp only [mul_pow]
  ring

private theorem bound_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (c : ι → ℝ)
    {κ : ℝ} (hf : ∀ i ∈ S, ∀ y ≥ 0, |f i y| ≤ c i * y^κ) :
    ∀ y ≥ 0, |∑ i ∈ S, f i y| ≤ (∑ i ∈ S, c i) * y^κ := by
  intro y hy
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => hf i hi y hy)

theorem deterministic_remainder_split {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) (n : ℕ) {κ : ℝ}
    (hlo : (n:ℝ) < κ) (hhi : κ < (n:ℝ)+1)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1)
    {q s y : ℝ} (hq : 0 ≤ q) (hs : 0 < s) (hy : 0 ≤ y) :
    R μ A n 0 (q*y/(1+s*y)) = logPart n q s y +
      ∑ j : Fin n, coeff μ A n j * ratioPart n (j.val+1) (moments μ A j.val) q s y := by
  let t := s+q
  have ht : 0 < t := hs.trans_le (le_add_of_nonneg_right hq)
  let F (z : ℝ) := R μ A n 0 (q*z/(1+s*z))
  let G (z : ℝ) := logPart n q s z + ∑ j : Fin n,
    coeff μ A n j * ratioPart n (j.val+1) (moments μ A j.val) q s z
  let a (k : ℕ) := (logCoeff k*(t^k-s^k)) +
    ∑ j : Fin n, coeff μ A n j *
      (moments μ A j.val*(q/t)^(j.val+1)*(jet (ExcursionRatioRemainder.ratio (j.val+1)) k*t^k) -
        (q/s)^(j.val+1)*(jet (ExcursionRatioRemainder.ratio (j.val+1)) k*s^k))
  have he (z : ℝ) (hz : 0 ≤ z) : F z-G z = ∑ k ∈ Finset.range (n+1), a k*z^k := by
    change R μ A n 0 (q*z/(1+s*z))-G z = _
    rw [raw_split μ A n hA hq hs hz]
    have hlog :
        (Real.log (1+t*z)-Real.log (1+s*z)) - logPart n q s z =
          ∑ k ∈ Finset.range (n+1), (logCoeff k*(t^k-s^k))*z^k := by
      dsimp only [logPart,t,ExcursionLogRemainderFTC.remainder]
      rw [show (Real.log (1+(s+q)*z)-Real.log (1+s*z)) -
          (Real.log (1+(s+q)*z)-ExcursionLogRemainderFTC.polynomial ((s+q)*z) n -
            (Real.log (1+s*z)-ExcursionLogRemainderFTC.polynomial (s*z) n)) =
          ExcursionLogRemainderFTC.polynomial ((s+q)*z) n -
            ExcursionLogRemainderFTC.polynomial (s*z) n by ring,
        log_poly_expansion,log_poly_expansion,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hrat (j : Fin n) :
        coeff μ A n j *
          (moments μ A j.val*(q/t)^(j.val+1)*ExcursionRatioRemainder.ratio (j.val+1) (t*z) -
            (q/s)^(j.val+1)*ExcursionRatioRemainder.ratio (j.val+1) (s*z)) -
          coeff μ A n j * ratioPart n (j.val+1) (moments μ A j.val) q s z =
        ∑ k ∈ Finset.range (n+1), (coeff μ A n j *
          (moments μ A j.val*(q/t)^(j.val+1)*(jet (ExcursionRatioRemainder.ratio (j.val+1)) k*t^k) -
            (q/s)^(j.val+1)*(jet (ExcursionRatioRemainder.ratio (j.val+1)) k*s^k)))*z^k := by
      let cc := coeff μ A n j
      let aa := moments μ A j.val*(q/t)^(j.val+1)
      let bb := (q/s)^(j.val+1)
      let r := ExcursionRatioRemainder.ratio (j.val+1)
      change cc*(aa*r (t*z)-bb*r (s*z)) -
        cc*(aa*(r (t*z)-ExcursionAnalyticB.P r n (t*z))-bb*(r (s*z)-ExcursionAnalyticB.P r n (s*z))) = _
      rw [show cc*(aa*r (t*z)-bb*r (s*z)) -
        cc*(aa*(r (t*z)-ExcursionAnalyticB.P r n (t*z))-bb*(r (s*z)-ExcursionAnalyticB.P r n (s*z))) =
          cc*(aa*ExcursionAnalyticB.P r n (t*z)-bb*ExcursionAnalyticB.P r n (s*z)) by ring]
      simp only [ExcursionAnalyticB.P,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [mul_sub,mul_pow]
      dsimp [cc,aa,bb,r]
      ring
    change (Real.log (1+t*z)-Real.log (1+s*z)) + _ - (logPart n q s z+_) = _
    rw [add_sub_add_comm,hlog, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hrat j)]
    rw [Finset.sum_comm]
    dsimp only [a]
    simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  obtain ⟨CF,hCF,hFb⟩ := ExcursionResidualCritical.actual_R0_bound μ A n hlo hhi hA hm
  have hk : 0 < κ := (Nat.cast_nonneg n).trans_lt hlo
  have hF (z : ℝ) (hz : 0 ≤ z) : |F z| ≤ (CF*q^κ)*z^κ := by
    have hd : 1 ≤ 1+s*z := le_add_of_nonneg_right (mul_nonneg hs.le hz)
    have hn : 0 ≤ q*z/(1+s*z) := div_nonneg (mul_nonneg hq hz) (zero_le_one.trans hd)
    calc
      _ ≤ CF*(q*z/(1+s*z))^κ := hFb _ hn
      _ ≤ CF*(q*z)^κ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hn (div_le_self (mul_nonneg hq hz) hd) hk.le) hCF
      _ = _ := by rw [Real.mul_rpow hq hz,mul_assoc]
  obtain ⟨CL,hCL,hLb⟩ := ExcursionMellinLogFactor.log_global_power n hk hlo hhi
  have hL (z : ℝ) (hz : 0 ≤ z) : |logPart n q s z| ≤ (CL*(t^κ+s^κ))*z^κ := by
    unfold logPart
    refine (abs_sub _ _).trans ( (add_le_add (hLb (t*z) (mul_nonneg ht.le hz))
      (hLb (s*z) (mul_nonneg hs.le hz))).trans_eq ?_)
    rw [Real.mul_rpow ht.le hz,Real.mul_rpow hs.le hz]
    ring
  classical
  choose Cj hCj hJ using fun j : Fin n => (ExcursionRatioRemainder.kernel_bounds n (j.val+1) hlo hhi).2
  let D (j : Fin n) := |coeff μ A n j| *
    (|moments μ A j.val*(q/t)^(j.val+1)| *Cj j*t^κ + |(q/s)^(j.val+1)| *Cj j*s^κ)
  have hD (j : Fin n) (z : ℝ) (hz : 0 ≤ z) :
      |coeff μ A n j*ratioPart n (j.val+1) (moments μ A j.val) q s z| ≤ D j*z^κ := by
    let aa := moments μ A j.val*(q/t)^(j.val+1)
    let bb := (q/s)^(j.val+1)
    let f := ExcursionRatioRemainder.rem n (j.val+1)
    have hsingle : |aa*f (t*z)-bb*f (s*z)| ≤
        (|aa| *Cj j*t^κ+|bb| *Cj j*s^κ)*z^κ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul aa (f (t*z)),abs_mul bb (f (s*z))]
      refine (add_le_add (mul_le_mul_of_nonneg_left (hJ j (t*z) (mul_nonneg ht.le hz)) (abs_nonneg aa))
        (mul_le_mul_of_nonneg_left (hJ j (s*z) (mul_nonneg hs.le hz)) (abs_nonneg bb))).trans_eq ?_
      rw [Real.mul_rpow ht.le hz,Real.mul_rpow hs.le hz]
      ring
    change |coeff μ A n j*(aa*f (t*z)-bb*f (s*z))| ≤ _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hsingle (abs_nonneg _)).trans_eq (by
      dsimp only [D,aa,bb]
      ring)
  have hG (z : ℝ) (hz : 0 ≤ z) : |G z| ≤ (CL*(t^κ+s^κ)+(∑ j : Fin n, D j))*z^κ := by
    refine (abs_add_le _ _).trans ((add_le_add (hL z hz)
      (bound_sum Finset.univ _ D (fun j _ => hD j) z hz)).trans_eq ?_)
    rw [add_mul]
  have h0 := ExcursionVanishingPolynomial.vanish n a hlo (CF*q^κ + (CL*(t^κ+s^κ)+∑ j : Fin n, D j))
    (by
      filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with z hz
      rw [← he z hz.le,add_mul]
      exact (abs_sub _ _).trans (add_le_add (hF z hz.le) (hG z hz.le)))
  apply sub_eq_zero.mp
  rw [he y hy]
  apply Finset.sum_eq_zero
  intro k hk
  rw [h0 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),zero_mul]

end ExcursionResidualMellinDecompose
end
