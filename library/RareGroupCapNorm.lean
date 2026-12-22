module

public import RareGroupProductNorm
public import RareGroupEnvelope
public import Mathlib.Algebra.Order.Field.GeomSum
public import RareActualCappedVisit
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace RareActualCappedVisit
theorem cap_uniform_eLpNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (r : ℕ → Ω → ℝ) (mr : ∀ j, Measurable (r j)) (hi : iIndepFun r μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {q R : ℝ}
    (hq : 0 < q) (hq' : q < 1) (hR : 0 ≤ R) (h : q*R < 1)
    (hn : ∀ j, eLpNorm (r j) p μ ≤ ENNReal.ofReal R) (d i : ℕ) :
    eLpNorm (cap (fun j w => q*r j w) ((1-q)/q) (d+1) i) p μ ≤
      ENNReal.ofReal (R + ((1-q)*R)/(1-q*R)) := by
  let P (n : ℕ) (w : Ω) := ∏ j ∈ Finset.range n, r (i+j) w
  let W (j : ℕ) : Ω → ℝ := ((1-q)*q^j) • P (j+1)
  let V : Ω → ℝ := q^d • P (d+1)
  have hr (j : ℕ) : eLpNorm (P j) p μ ≤ ENNReal.ofReal (R^j) := by
    have hh := RareGroupProductNorm.independent_product μ (Finset.range j)
      (fun k => r (i+k)) (fun k => mr (i+k))
      (hi.precomp (fun a b eq => Nat.add_left_cancel eq)) (ne_of_gt (zero_lt_one.trans_le hp)) hp'
    dsimp only [P]
    rw [hh,ENNReal.ofReal_pow hR]
    calc
      _ ≤ ∏ k ∈ Finset.range j, ENNReal.ofReal R := Finset.prod_le_prod (fun k _ => hn (i+k))
      _ = _ := by simp
  have hw (j : ℕ) : eLpNorm (W j) p μ ≤ ENNReal.ofReal (((1-q)*R)*(q*R)^j) := by
    have hpos : 0 ≤ (1-q)*q^j := mul_nonneg (by linarith) (pow_nonneg hq.le _)
    unfold W
    rw [eLpNorm_const_smul,Real.eNorm_eq_ofReal hpos]
    apply (mul_le_mul_right (hr (j+1)) _).trans_eq
    rw [← ENNReal.ofReal_mul hpos]
    congr 1
    rw [mul_pow,pow_succ]
    ring
  have hv : eLpNorm V p μ ≤ ENNReal.ofReal R := by
    have hpos := pow_nonneg hq.le d
    unfold V
    rw [eLpNorm_const_smul,Real.eNorm_eq_ofReal hpos]
    apply (mul_le_mul_right (hr (d+1)) _).trans
    rw [← ENNReal.ofReal_mul hpos]
    apply ENNReal.ofReal_le_ofReal
    rw [show q^d*R^(d+1) = (q*R)^d*R by rw [mul_pow,pow_succ]; ring]
    exact mul_le_of_le_one_left hR (pow_le_one₀ (mul_nonneg hq.le hR) h.le)
  have heq : cap (fun j w => q*r j w) ((1-q)/q) (d+1) i = (∑ j ∈ Finset.range d, W j)+V := by
    funext w
    simpa [W,V,P,Finset.sum_apply] using cap_geometric_density r q d i w hq.ne'
  rw [heq]
  apply (eLpNorm_add_le hp).trans
  have hs : eLpNorm (∑ j ∈ Finset.range d, W j) p μ ≤ ENNReal.ofReal (((1-q)*R)/(1-q*R)) := by
    apply (eLpNorm_sum_le hp).trans
    apply (Finset.sum_le_sum (fun j _ => hw j)).trans
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (mul_nonneg (by linarith) hR) (pow_nonneg (mul_nonneg hq.le hR) _))]
    apply ENNReal.ofReal_le_ofReal
    rw [← Finset.mul_sum, show (1-q)*R/(1-q*R) = ((1-q)*R)*(1/(1-q*R)) by ring]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) hR)
    simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := d) (mul_nonneg hq.le hR) h
  rw [add_comm R, ENNReal.ofReal_add (by positivity) hR]
  exact add_le_add hs hv

open RareGroupEnvelope
noncomputable def canonicalWeight (q : ℝ) (d : ℕ) (j : Fin (d+1)) : ℝ :=
  q^(j:ℕ) * (if (j:ℕ)=d then 1 else 1-q)

theorem canonical_single {Y : Type*} (r : Y → ℝ) (q : ℝ) (hq : q ≠ 0)
    (d i : ℕ) (w : ℕ → Y) :
    single (canonicalWeight q d) (fun j => (j:ℕ)+1) r i w =
      cap (fun j (w : ℕ → Y) => q*r (w j)) ((1-q)/q) (d+1) i w := by
  rw [cap_geometric_density _ _ _ _ _ hq]
  unfold single
  rw [Fin.sum_univ_castSucc]
  have he (j : Fin d) : (j:ℕ) ≠ d := ne_of_lt j.isLt
  simp only [canonicalWeight,Fin.val_castSucc,Fin.val_last,ite_true,
    ite_eq_right (he _),mul_one,visit]
  have hF : (∑ x : Fin d, q^(x:ℕ) * (1-q) *
       ∏ j ∈ Finset.range ((x:ℕ)+1), r (w (i+j))) =
       ∑ j ∈ Finset.range d, q^j*(1-q)*∏ k ∈ Finset.range (j+1), r (w (i+k)) :=
    Fin.sum_univ_eq_sum_range (fun j => q^j*(1-q)*∏ k ∈ Finset.range (j+1), r (w (i+k))) d
  rw [hF]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring
theorem canonicalWeight_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (d : ℕ)
    (j : Fin (d+1)) : 0 ≤ canonicalWeight q d j := by
  unfold canonicalWeight
  apply mul_nonneg (pow_nonneg hq _)
  split <;> linarith

theorem canonicalWeight_sum (q : ℝ) (d : ℕ) :
    (∑ j : Fin (d+1), canonicalWeight q d j) = 1 := by
  rw [Fin.sum_univ_castSucc]
  have he (j : Fin d) : (j:ℕ) ≠ d := ne_of_lt j.isLt
  simp only [canonicalWeight,Fin.val_castSucc,Fin.val_last,ite_true,
    ite_eq_right (he _),mul_one]
  rw [show (∑ j : Fin d, q^(j:ℕ)*(1-q)) = ∑ j ∈ Finset.range d, q^j*(1-q) from
    Fin.sum_univ_eq_sum_range (fun j => q^j*(1-q)) d]
  clear he
  induction d with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ,pow_succ]; linarith


end RareActualCappedVisit
