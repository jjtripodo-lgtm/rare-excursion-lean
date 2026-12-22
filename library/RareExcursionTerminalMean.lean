module

public import RareExcursionComposition
public import ExcursionPrefixExistence
public import RareExcursionLogCoupling
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace RareExcursionTerminalMean
open RareExcursionComposition

def D {R : Type*} [Semiring R] (A : ℕ → R) : ℕ → R
  | 0 => 0
  | n+1 => A n * (1+D A n)

theorem D_formula {R : Type*} [CommSemiring R] (A : ℕ → R) (n : Nat) :
    D A n = ∑ k ∈ Finset.range n, ∏ j ∈ Finset.range n, if k ≤ j then A j else 1 := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    rw [D, ih, Finset.sum_range_succ, mul_add, mul_one, Finset.mul_sum]
    simp only [Finset.prod_range_succ, le_refl, ite_true]
    have hEq : (∏ j ∈ Finset.range n, if n ≤ j then A j else 1) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      rw [ite_eq_right (Nat.not_le_of_gt (Finset.mem_range.mp hj))]
    rw [hEq, one_mul, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    simp [show k ≤ n from Nat.le_of_lt (Finset.mem_range.mp hk), mul_comm]

theorem D_ofReal (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) (n : Nat) :
    ENNReal.ofReal (drive A n) = D (fun j => ENNReal.ofReal (A j)) n := by
  induction n with
  | zero => simp [drive,D]
  | succ n ih =>
    have hb : ∀ j, 0 ≤ drive A j := by
      intro j
      induction j with
      | zero => simp [drive]
      | succ j hj => exact mul_nonneg (hA j) (add_nonneg zero_le_one hj)
    rw [drive,D, ENNReal.ofReal_mul (hA n), ENNReal.ofReal_add zero_le_one (hb n),
      ENNReal.ofReal_one, ih]

theorem iid_drive_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (A j)) (hA : ∀ j x, 0 ≤ A j x)
    (hi : ProbabilityTheory.iIndepFun A μ) (r : ℝ≥0∞)
    (hr : ∀ j, (∫⁻ x, ENNReal.ofReal (A j x) ∂μ) = r)
    [IsProbabilityMeasure μ] (n : Nat) :
    (∫⁻ x, ENNReal.ofReal (drive (fun j => A j x) n) ∂μ) = D (fun _ => r) n := by
  let V (k j : Nat) (x : Ω) := if k ≤ j then ENNReal.ofReal (A j x) else 1
  have hmV (k j : Nat) : Measurable (V k j) := by
    by_cases h : k ≤ j
    · simpa [V,h] using (hm j).ennreal_ofReal
    · simp [V,h]
  have hiV (k : Nat) : ProbabilityTheory.iIndepFun (V k) μ := by
    let φ (j : Nat) (x : ℝ) := if k ≤ j then ENNReal.ofReal x else 1
    have hφ (j : Nat) : Measurable (φ j) := by
      by_cases h : k ≤ j
      · simpa [φ,h] using ENNReal.measurable_ofReal
      · simp [φ,h]
    exact hi.comp φ hφ
  simp_rw [D_ofReal _ (fun j => hA j _), D_formula]
  change (∫⁻ x, ∑ k ∈ Finset.range n, ∏ j ∈ Finset.range n, V k j x ∂μ) = _
  rw [lintegral_finsetSum _ (fun k _ => Finset.measurable_prod _ (fun j _ => hmV k j))]
  apply Finset.sum_congr rfl
  intro k _
  rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun _ _ (hiV k) (hmV k)]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : k ≤ j <;> simp [V,h,hr]


theorem iid_terminal_log_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (A j)) (hA : ∀ j x, 0 ≤ A j x)
    (hi : ProbabilityTheory.iIndepFun A μ) (r : ℝ≥0∞)
    (hr : ∀ j, (∫⁻ x, ENNReal.ofReal (A j x) ∂μ) = r)
    [IsProbabilityMeasure μ] {t x K : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hK : 0 ≤ K) (n : Nat) :
    (∫⁻ ω, ENNReal.ofReal (Real.log (1+K*forced (fun j => A j ω) t x n)) ∂μ) ≤
      ENNReal.ofReal K * (ENNReal.ofReal t * D (fun _ => r) n + r^n * ENNReal.ofReal x) := by
  let u : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (drive (fun j => A j ω) n)
  let v : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (prod (fun j => A j ω) n)
  have hu₀ : ∀ j, Measurable (fun ω => drive (fun i => A i ω) j) := by
    intro j
    induction j with
    | zero => exact measurable_const
    | succ j ih => exact (hm j).mul (measurable_const.add ih)
  have hu : Measurable u := (hu₀ n).ennreal_ofReal
  have hv : Measurable v := by
    dsimp [v]
    simp_rw [RareExcursionLogCoupling.prefix_prod]
    exact (Finset.measurable_prod _ (fun j _ => hm j)).ennreal_ofReal
  have hvE : (∫⁻ ω, v ω ∂μ) = r^n := by
    simpa [v, RareExcursionLogCoupling.prefix_prod] using
      ExcursionPrefixAE.iid_prefix_moment μ A 1 zero_le_one hm hA hi r
        (by simpa using hr) n
  have hUM : ∀ ω j, 0 ≤ drive (fun i => A i ω) j := by
    intro ω j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact mul_nonneg (hA j ω) (add_nonneg zero_le_one ih)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal K * (ENNReal.ofReal t * u ω + v ω * ENNReal.ofReal x) ∂μ := by
      apply lintegral_mono
      intro ω
      have hF := forced_nonneg (fun j => A j ω) (fun j => hA j ω) ht hx n
      have hL := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + K * forced (fun j => A j ω) t x n)
      have hL' : Real.log (1+K*forced (fun j => A j ω) t x n) ≤
          K*(t*drive (fun j => A j ω) n + prod (fun j => A j ω) n*x) :=
        (by linarith : Real.log (1+K*forced (fun j => A j ω) t x n) ≤
          K*forced (fun j => A j ω) t x n).trans
            (mul_le_mul_of_nonneg_left (forced_affine _ (fun j => hA j ω) ht hx n) hK)
      refine (ENNReal.ofReal_le_ofReal hL').trans_eq ?_
      rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_add (mul_nonneg ht (hUM ω n))
        (mul_nonneg (prod_nonneg _ (fun j => hA j ω) n) hx), ENNReal.ofReal_mul ht,
        ENNReal.ofReal_mul (prod_nonneg _ (fun j => hA j ω) n)]
    _ = _ := by
      have hsum : Measurable (fun ω => ENNReal.ofReal t * u ω + v ω * ENNReal.ofReal x) :=
        (measurable_const.mul hu).add (hv.mul measurable_const)
      rw [lintegral_const_mul _ hsum]
      have hleft : Measurable (fun ω => ENNReal.ofReal t * u ω) := measurable_const.mul hu
      rw [lintegral_add_left hleft, lintegral_const_mul _ hu, lintegral_mul_const _ hv]
      change _ * (_ * (∫⁻ ω, ENNReal.ofReal (drive (fun j => A j ω) n) ∂μ) +
        (∫⁻ ω, v ω ∂μ) * _) = _
      rw [iid_drive_mean μ A hm hA hi r hr n, hvE]
end RareExcursionTerminalMean
