module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

namespace ExcursionTaylorBridge
open scoped BigOperators Matrix
variable {K : Type*} [Field K]

def invPrefix (j n : ℕ) (u : K) : K :=
  ∑ a ∈ Finset.range (n+1), ((j+a).choose j : K) * u^a

theorem invPrefix_zero (n : ℕ) (u : K) :
    (1-u)*invPrefix 0 n u = 1-u^(n+1) := by
  induction n with
  | zero => simp [invPrefix]
  | succ n ih =>
    unfold invPrefix at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_succ]
    ring

theorem invPrefix_step (j n : ℕ) (u : K) :
    (1-u)*invPrefix (j+1) n u =
       invPrefix j n u - (((j+1+n).choose (j+1) : ℕ) : K)*u^(n+1) := by
  induction n with
  | zero => simp [invPrefix]
  | succ n ih =>
    unfold invPrefix at ih ⊢
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [mul_add, ih]
    have hc : ((j+1+(n+1)).choose (j+1) : K) =
        ((j+1+n).choose (j+1) : K) + ((j+(n+1)).choose j : K) := by
      have h : (j+1+(n+1)).choose (j+1) =
          (j+1+n).choose (j+1) + (j+(n+1)).choose j := by
        have hh : j+1+n = j+(n+1) := by omega
        rw [show j+1+(n+1)=(j+1+n)+1 by omega, Nat.choose_succ_succ]
        rw [← hh, add_comm]
      simpa only [Nat.cast_add] using congrArg (fun z : ℕ => (z : K)) h
    rw [hc, pow_succ u (n+1)]
    ring

def denominatorTail (n : ℕ) (u : K) : ℕ → K
  | 0 => 1
  | j+1 => denominatorTail n u j + (1-u)^(j+1) * ((j+1+n).choose (j+1) : K)

theorem invPrefix_exact (j n : ℕ) (u : K) :
    (1-u)^(j+1)*invPrefix j n u = 1-u^(n+1)*denominatorTail n u j := by
  induction j with
  | zero => simpa [denominatorTail] using invPrefix_zero n u
  | succ j ih =>
    rw [pow_succ (1-u), mul_assoc, invPrefix_step, mul_sub, ih, denominatorTail]
    ring

theorem fractional_shift_exact (j n : ℕ) (s u : K) (hu : 1-u ≠ 0) :
    ((s+u)/(1-u))^(j+1) =
      (s+u)^(j+1)*invPrefix j n u +
        u^(n+1)*((s+u)^(j+1)*denominatorTail n u j/(1-u)^(j+1)) := by
  rw [div_pow]
  have hd : (1-u)^(j+1) ≠ 0 := pow_ne_zero _ hu
  field_simp [hd]
  rw [invPrefix_exact]
  ring


open Polynomial

noncomputable def prefixPoly (j n : ℕ) : Polynomial K :=
  ∑ b ∈ Finset.range (n+1), C ((j+b).choose j : K) * X^b

theorem prefixPoly_eval (j n : ℕ) (u : K) :
    (prefixPoly (K:=K) j n).eval u = invPrefix j n u := by
  unfold prefixPoly invPrefix
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

theorem prefixPoly_coeff (j n b : ℕ) (h : b ≤ n) :
    (prefixPoly (K:=K) j n).coeff b = ((j+b).choose j : K) := by
  unfold prefixPoly
  simp only [Polynomial.finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a ha hab
    simp [Ne.symm hab]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim

noncomputable def mixedBlock (j n a : ℕ) : Polynomial K :=
  C ((j+1).choose a : K) * (X^(j+1-a) * prefixPoly j n)

theorem mixedBlock_coeff (j n a i : ℕ) (ha : a ≤ j+1) (hi : i+1 ≤ n) :
    (mixedBlock (K:=K) j n a).coeff (i+1) =
      ((j+1).choose a : K) * ((i+a).choose j : K) := by
  unfold mixedBlock
  rw [coeff_C_mul, coeff_X_pow_mul']
  split
  next h =>
    rw [prefixPoly_coeff _ _ _ (by omega)]
    rw [show j+(i+1-(j+1-a)) = i+a by omega]
  next h =>
    rw [Nat.choose_eq_zero_of_lt (show i+a < j by omega), Nat.cast_zero, mul_zero]

theorem fractional_shift_mixed (j n : ℕ) (s u : K) (hu : 1-u ≠ 0) :
    ((s+u)/(1-u))^(j+1) =
      (∑ a ∈ Finset.range (j+2), s^a * (mixedBlock (K:=K) j n a).eval u) +
      u^(n+1)*((s+u)^(j+1)*denominatorTail n u j/(1-u)^(j+1)) := by
  rw [fractional_shift_exact j n s u hu]
  congr 1
  rw [add_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [mixedBlock, eval_mul, eval_C, eval_pow, eval_X, prefixPoly_eval]
  ring



open Filter Topology
theorem eval_smooth (p : Polynomial ℝ) (r : ℕ) :
    ContDiff ℝ r p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial a c =>
    have hi : ContDiff ℝ r (fun u : ℝ => u) := contDiff_id
    rw [show (monomial a c : Polynomial ℝ).eval = (fun u : ℝ => c*u^a) from funext (fun x => eval_monomial)]
    exact contDiff_const.mul (hi.pow a)

theorem eval_taylor (p : Polynomial ℝ) (r : ℕ) :
    iteratedDeriv r p.eval 0 = (r.factorial : ℝ)*p.coeff r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, Polynomial.coeff_add, mul_add]
    rw [iteratedDeriv_fun_add (eval_smooth p r).contDiffAt (eval_smooth q r).contDiffAt, hp, hq]
  | monomial a c =>
    simp only [Polynomial.eval_monomial, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_pow_zero, Polynomial.coeff_monomial_apply]
    by_cases he : r = a
    · subst a; simp [mul_comm]
    · simp [he, Ne.symm he]

theorem tail_smooth (n j r : ℕ) : ContDiff ℝ r (fun u : ℝ => denominatorTail n u j) := by
  induction j with
  | zero => simp only [denominatorTail]; exact contDiff_const
  | succ j ih =>
    simp only [denominatorTail]
    exact ih.add (((contDiff_const.sub contDiff_id).pow _).mul contDiff_const)

theorem vanishing_taylor {f : ℝ → ℝ} (r n : ℕ) (h : r < n)
    (hf : ContDiffAt ℝ r f 0) :
    iteratedDeriv r (fun u : ℝ => u^n * f u) 0 = 0 := by
  have hi : ContDiff ℝ r (fun u : ℝ => u) := contDiff_id
  rw [iteratedDeriv_fun_mul (hi.pow n).contDiffAt hf]
  apply Finset.sum_eq_zero
  intro i hi
  have hh : i ≠ n := by have := Finset.mem_range.mp hi; omega
  simp only [iteratedDeriv_fun_pow_zero, ite_eq_right hh, Nat.cast_zero, mul_zero, zero_mul]

noncomputable def mixedPrefix (j n : ℕ) (s : ℝ) : Polynomial ℝ :=
  ∑ a ∈ Finset.range (j+2), C (s^a) * mixedBlock j n a

theorem fractional_iteratedDeriv (j n r : ℕ) (hr : r ≤ n) (s : ℝ) :
    iteratedDeriv r (fun u : ℝ => ((s+u)/(1-u))^(j+1)) 0 =
    (r.factorial : ℝ) * (mixedPrefix j n s).coeff r := by
  let R : ℝ → ℝ := fun u => (s+u)^(j+1)*denominatorTail n u j/(1-u)^(j+1)
  have hR : ContDiffAt ℝ r R 0 := by
    dsimp [R]
    apply ContDiffAt.div
    · exact ((contDiff_const.add contDiff_id).pow _).contDiffAt.mul (tail_smooth n j r).contDiffAt
    · exact ((contDiff_const.sub contDiff_id).pow _).contDiffAt
    · simp
  have hnear : ∀ᶠ u : ℝ in 𝓝 0, 1-u ≠ 0 :=
    ((isOpen_ne_fun (f := fun u : ℝ => 1-u) (g := fun _ => 0)
      (continuous_const.sub continuous_id) continuous_const).mem_nhds (by simp))
  have heq : (fun u : ℝ => ((s+u)/(1-u))^(j+1)) =ᶠ[𝓝 0]
      (fun u => (mixedPrefix j n s).eval u + u^(n+1)*R u) := by
    filter_upwards [hnear] with u hu
    rw [fractional_shift_mixed j n s u hu]
    simp only [mixedPrefix, eval_finsetSum, eval_mul, eval_C, R]
  have hi : ContDiff ℝ r (fun u : ℝ => u) := contDiff_id
  rw [heq.iteratedDeriv_eq r,
    iteratedDeriv_fun_add (eval_smooth _ r).contDiffAt ((hi.pow (n+1)).contDiffAt.mul hR),
    vanishing_taylor r (n+1) (by omega) hR, add_zero, eval_taylor]



theorem fractional_kernel_actual (j n i : ℕ) (hi : i+1 ≤ n) (s : ℝ) :
    iteratedDeriv (i+1) (fun u : ℝ => ((s+u)/(1-u))^(j+1)) 0 =
    ((i+1).factorial : ℝ) *
      ∑ a ∈ Finset.range (j+2), s^a * ((j+1).choose a : ℝ) * ((i+a).choose j : ℝ) := by
  rw [fractional_iteratedDeriv j n (i+1) hi s]
  congr 1
  unfold mixedPrefix
  simp only [Polynomial.finsetSum_coeff, coeff_C_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have h : a ≤ j+1 := by have := Finset.mem_range.mp ha; omega
  rw [mixedBlock_coeff j n a i h hi]
  ring


theorem log_kernel_actual (i : ℕ) :
    iteratedDeriv (i+1) (fun u : ℝ => -Real.log (1-u)) 0 = (i.factorial:ℝ) := by
  have hnear : ∀ᶠ u : ℝ in 𝓝 0, 1-u ≠ 0 :=
    ((isOpen_ne_fun (f := fun u : ℝ => 1-u) (g := fun _ => 0)
      (continuous_const.sub continuous_id) continuous_const).mem_nhds (by simp))
  have heq : deriv (fun u : ℝ => -Real.log (1-u)) =ᶠ[𝓝 0]
      (fun u => 1 + (0+u)/(1-u)) := by
    filter_upwards [hnear] with u hu
    have hsub : HasDerivAt (fun v : ℝ => 1-v) (-1) u := by
      have hid : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
      simpa only [Pi.sub_def, zero_sub] using (hasDerivAt_const u (1:ℝ)).sub hid
    have hd := ((Real.hasDerivAt_log hu).comp u hsub).neg.deriv
    change deriv (fun v : ℝ => -Real.log (1-v)) u = -((1-u)⁻¹ * (-1)) at hd
    rw [hd]
    field_simp [hu]
    ring
  rw [iteratedDeriv_succ', heq.iteratedDeriv_eq i]
  cases i with
  | zero => simp
  | succ i =>
    rw [iteratedDeriv_const_add (Nat.succ_pos i) 1]
    have hd := fractional_kernel_actual 0 (i+1) i (le_refl _) 0
    simpa [Finset.sum_range_succ] using hd


noncomputable def matrixKernel (j i : ℕ) (s : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (j+2), s^a * ((j+1).choose a : ℝ) * ((i+a).choose j : ℝ)

theorem matrixKernel_zero (j i : ℕ) :
    matrixKernel j i 0 = (i.choose j : ℝ) := by
  unfold matrixKernel
  rw [Finset.sum_range_succ']
  simp

noncomputable def correctorMatrix (n : ℕ) (m : ℕ → ℝ) (s : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if i=j then 1 else 0) - m j.val * matrixKernel j.val i.val s

theorem correctorMatrix_lower (n : ℕ) (m : ℕ → ℝ) :
    (correctorMatrix n m 0).IsLowerTriangular := by
  intro i j h
  unfold correctorMatrix
  have hlt : i.val < j.val := h
  have hne : i ≠ j := fun e => (Nat.ne_of_lt hlt) (congrArg Fin.val e)
  simp [hne, matrixKernel_zero, Nat.choose_eq_zero_of_lt hlt]

theorem correctorMatrix_det_zero (n : ℕ) (m : ℕ → ℝ) :
    (correctorMatrix n m 0).det = ∏ i : Fin n, (1-m i.val) := by
  rw [Matrix.det_of_isLowerTriangular _ (correctorMatrix_lower n m)]
  apply Finset.prod_congr rfl
  intro i _
  simp [correctorMatrix, matrixKernel_zero]

theorem correctorMatrix_continuous (n : ℕ) (m : ℕ → ℝ) :
    Continuous (correctorMatrix n m) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun s : ℝ => (if i=j then 1 else 0) - m j.val * matrixKernel j.val i.val s)
  apply continuous_const.sub (continuous_const.mul _)
  change Continuous (fun s : ℝ => ∑ a ∈ Finset.range (j.val+2),
    s^a * ((j.val+1).choose a : ℝ) * ((i.val+a).choose j.val : ℝ))
  exact continuous_finsetSum _ (fun a _ => ((continuous_id.pow _).mul continuous_const).mul continuous_const)

theorem correctorMatrix_locally_nonsingular (n : ℕ) (m : ℕ → ℝ)
    (hm : ∀ i : Fin n, m i.val ≠ 1) :
    ∀ᶠ s in 𝓝 (0:ℝ), IsUnit (correctorMatrix n m s).det := by
  have h : (correctorMatrix n m 0).det ≠ 0 := by
    rw [correctorMatrix_det_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (Ne.symm (hm i)))
  filter_upwards [(correctorMatrix_continuous n m).matrix_det.continuousAt.eventually_ne h] with s hs
  exact isUnit_iff_ne_zero.mpr hs

noncomputable def force (n : ℕ) (i : Fin n) : ℝ := (1:ℝ)/(i.val+1:ℕ)

noncomputable def analyticCandidate (n : ℕ) (m : ℕ → ℝ) (s : ℝ) : Fin n → ℝ :=
  (correctorMatrix n m s)⁻¹ *ᵥ force n

theorem analyticCandidate_solves (n : ℕ) (m : ℕ → ℝ)
    (hm : ∀ i : Fin n, m i.val ≠ 1) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      correctorMatrix n m s *ᵥ analyticCandidate n m s = force n := by
  filter_upwards [correctorMatrix_locally_nonsingular n m hm] with s hs
  rw [analyticCandidate, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hs, Matrix.one_mulVec]



noncomputable def signedResidual (n : ℕ) (m : ℕ → ℝ) (d : Fin n → ℝ)
    (s u : ℝ) : ℝ :=
  -Real.log (1-u) + ∑ j : Fin n,
    d j * (m j.val * ((s+u)/(1-u))^(j.val+1) - u^(j.val+1))

theorem frac_smooth (j r : ℕ) (s : ℝ) :
    ContDiffAt ℝ r (fun u : ℝ => ((s+u)/(1-u))^(j+1)) 0 := by
  have hi : ContDiff ℝ r (fun u : ℝ => u) := contDiff_id
  exact ((contDiff_const.add hi).contDiffAt.div
    (contDiff_const.sub hi).contDiffAt (by simp)).pow _

theorem residual_cancel_from_solution (n : ℕ) (m : ℕ → ℝ) (d : Fin n → ℝ)
    (s : ℝ) (hh : correctorMatrix n m s *ᵥ d = force n) (i : Fin n) :
    iteratedDeriv (i.val+1) (signedResidual n m d s) 0 = 0 := by
  let r := i.val+1
  have hi : ContDiff ℝ r (fun u : ℝ => u) := contDiff_id
  have hlog : ContDiffAt ℝ r (fun u : ℝ => -Real.log (1-u)) 0 :=
    ((contDiff_const.sub hi).contDiffAt.log (by simp)).neg
  have hterm (j : Fin n) : ContDiffAt ℝ r (fun u : ℝ =>
      d j * (m j.val * ((s+u)/(1-u))^(j.val+1) - u^(j.val+1))) 0 :=
    contDiffAt_const.mul ((contDiffAt_const.mul (frac_smooth j.val r s)).sub
      (hi.pow _).contDiffAt)
  unfold signedResidual
  rw [iteratedDeriv_fun_add hlog (ContDiffAt.sum fun j _ => hterm j),
      iteratedDeriv_fun_sum (fun j _ => hterm j), log_kernel_actual]
  have hD (j : Fin n) :
      iteratedDeriv r (fun u : ℝ =>
        d j * (m j.val * ((s+u)/(1-u))^(j.val+1) - u^(j.val+1))) 0 =
        (r.factorial:ℝ) * (((m j.val * matrixKernel j.val i.val s) -
          (if i=j then 1 else 0)) * d j) := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub
      (contDiffAt_const.mul (frac_smooth j.val r s)) (hi.pow _).contDiffAt,
      iteratedDeriv_const_mul_field, fractional_kernel_actual j.val r i.val (le_refl _) s,
      iteratedDeriv_fun_pow_zero]
    rw [Nat.cast_ite, Nat.cast_zero]
    change d j * (m j.val * ((r.factorial:ℝ) * matrixKernel j.val i.val s) -
      (if r=j.val+1 then ((j.val+1).factorial:ℝ) else 0)) = _
    by_cases he : i=j
    · subst j
      dsimp [r]
      simp only [ite_true]
      ring
    · have hne : r ≠ j.val+1 := fun h => he (Fin.ext (by unfold r at h; omega))
      simp [he,hne]
      ring
  simp_rw [hD, ← Finset.mul_sum]
  have hrow : (∑ j : Fin n, (correctorMatrix n m s i j)*d j) = force n i := congrFun hh i
  have hneg : (∑ j : Fin n, ((m j.val * matrixKernel j.val i.val s) -
          (if i=j then 1 else 0)) * d j) = -force n i := by
    rw [← hrow, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    unfold correctorMatrix
    ring
  rw [hneg]
  unfold force
  have hr : (r.factorial:ℝ) = (r:ℝ)*(i.val.factorial:ℝ) := by simp [r,Nat.factorial_succ]
  have hnz : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold r; omega)
  rw [hr]
  change (i.val.factorial:ℝ) + ((r:ℝ)*(i.val.factorial:ℝ))*(-(1/(r:ℝ))) = 0
  field_simp [hnz]
  ring

theorem local_actual_cancellation (n : ℕ) (m : ℕ → ℝ)
    (hm : ∀ i : Fin n, m i.val ≠ 1) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ i : Fin n,
      iteratedDeriv (i.val+1) (signedResidual n m (analyticCandidate n m s) s) 0 = 0 := by
  filter_upwards [analyticCandidate_solves n m hm] with s hs
  exact fun i => residual_cancel_from_solution n m _ s hs i



open MeasureTheory

noncomputable def corrector (n : ℕ) (d : Fin n → ℝ) (u : ℝ) : ℝ :=
  ∑ j : Fin n, d j * u^(j.val+1)

noncomputable def moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) (j : ℕ) : ℝ :=
  ∫ ω, (A ω)^(j+1) ∂μ

theorem corrector_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (d : Fin n → ℝ) (v : ℝ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ) :
    (∫ ω, corrector n d (A ω * v) ∂μ) =
      ∑ j : Fin n, d j * (moments μ A j.val * v^(j.val+1)) := by
  unfold corrector moments
  have he (j : Fin n) : Integrable (fun ω => d j * (A ω * v)^(j.val+1)) μ := by
    simpa only [mul_pow, mul_assoc] using ((hA j).mul_const (v^(j.val+1))).const_mul (d j)
  rw [integral_finsetSum _ (fun j _ => he j)]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [mul_pow, integral_const_mul, integral_mul_const]

noncomputable def lawResidual {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (d : Fin n → ℝ) (s u : ℝ) : ℝ :=
    -Real.log (1-u) + (∫ ω, corrector n d (A ω * ((s+u)/(1-u))) ∂μ) -
    corrector n d u

theorem lawResidual_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (d : Fin n → ℝ) (s u : ℝ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ) :
    lawResidual μ A n d s u = signedResidual n (moments μ A) d s u := by
  unfold lawResidual signedResidual
  rw [corrector_integral _ _ _ _ _ hA]
  simp only [mul_sub, Finset.sum_sub_distrib, corrector]
  ring

theorem local_actual_law_cancellation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ i : Fin n,
      iteratedDeriv (i.val+1)
        (lawResidual μ A n (analyticCandidate n (moments μ A) s) s) 0 = 0 := by
  filter_upwards [local_actual_cancellation n (moments μ A) hm] with s hs
  intro i
  have he : lawResidual μ A n (analyticCandidate n (moments μ A) s) s =
      signedResidual n (moments μ A) (analyticCandidate n (moments μ A) s) s :=
    funext (fun u => lawResidual_eq μ A n _ s u hA)
  rw [he]
  exact hs i



noncomputable def origCorrector (n : ℕ) (d : Fin n → ℝ) (y : ℝ) : ℝ :=
   -corrector n d (-y)

noncomputable def rawOrigResidual {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (d : Fin n → ℝ) (t y : ℝ) : ℝ :=
    Real.log (1+y) + (∫ ω, origCorrector n d (A ω * ((t+y)/(1+y))) ∂μ) -
    origCorrector n d y

noncomputable def centeredOrigResidual {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → ℝ) (n : ℕ) (d : Fin n → ℝ) (t y : ℝ) : ℝ :=
    rawOrigResidual μ A n d t y - rawOrigResidual μ A n d t 0

theorem orig_eq_neg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (d : Fin n → ℝ) (t y : ℝ) :
    rawOrigResidual μ A n d t y = -lawResidual μ A n d (-t) (-y) := by
  unfold rawOrigResidual origCorrector lawResidual
  rw [integral_neg]
  simp only [sub_neg_eq_add]
  rw [show (fun ω => corrector n d (-(A ω * ((t+y)/(1+y))))) =
      (fun ω => corrector n d (A ω * ((-t + -y)/(1+y)))) by
        funext ω
        congr 1
        rw [← neg_add, neg_div, mul_neg]]
  ring

theorem local_original_law_cancellation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) (n : ℕ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      let d := analyticCandidate n (moments μ A) (-t)
      centeredOrigResidual μ A n d t 0 = 0 ∧
      ∀ i : Fin n, iteratedDeriv (i.val+1) (centeredOrigResidual μ A n d t) 0 = 0 := by
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
  filter_upwards [hneg.eventually (local_actual_law_cancellation μ A n hA hm)] with t ht
  dsimp only
  constructor
  · simp [centeredOrigResidual]
  · intro i
    let d := analyticCandidate n (moments μ A) (-t)
    change iteratedDeriv (i.val+1) (centeredOrigResidual μ A n d t) 0 = 0
    have he : centeredOrigResidual μ A n d t =
        (fun y => -rawOrigResidual μ A n d t 0 -
          lawResidual μ A n d (-t) (-y)) := by
      funext y
      unfold centeredOrigResidual
      rw [orig_eq_neg μ A n d t y]
      ring
    rw [he, iteratedDeriv_const_sub (Nat.succ_pos _), iteratedDeriv_neg,
        iteratedDeriv_comp_neg, neg_zero]
    change -((-1 : ℝ)^(i.val+1) • iteratedDeriv (i.val+1) (lawResidual μ A n d (-t)) 0)=0
    rw [ht i, smul_zero, neg_zero]



theorem orig_center_eq_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (d : Fin n → ℝ) (t : ℝ) :
    rawOrigResidual μ A n d t 0 = ∫ ω, origCorrector n d (A ω*t) ∂μ := by
  simp [rawOrigResidual,origCorrector,corrector]


theorem matrix_entry_analytic (n : ℕ) (m : ℕ → ℝ) (i j : Fin n) :
    AnalyticAt ℝ (fun s : ℝ => correctorMatrix n m s i j) 0 := by
  unfold correctorMatrix
  apply analyticAt_const.sub (analyticAt_const.mul _)
  change AnalyticAt ℝ (fun s : ℝ => ∑ a ∈ Finset.range (j.val+2),
    s^a * ((j.val+1).choose a : ℝ) * ((i.val+a).choose j.val : ℝ)) 0
  refine Finset.analyticAt_fun_sum _ fun a _ => ?_
  exact (((analyticAt_id.pow _).mul analyticAt_const).mul analyticAt_const)

theorem det_entry_analytic (n : ℕ) (F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, AnalyticAt ℝ (fun s => F s i j) 0) :
    AnalyticAt ℝ (fun s => (F s).det) 0 := by
  simp only [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ (fun σ _ => analyticAt_const.mul ?_)
  exact Finset.analyticAt_fun_prod (f := fun i s => F s (σ i) i) Finset.univ (fun i _ => h _ _)

theorem corrector_analytic (n : ℕ) (m : ℕ → ℝ)
    (hm : ∀ i : Fin n, m i.val ≠ 1) (i : Fin n) :
    AnalyticAt ℝ (fun s => analyticCandidate n m s i) 0 := by
  have hden := det_entry_analytic n (correctorMatrix n m) (matrix_entry_analytic n m)
  have hnum := det_entry_analytic n
    (fun s => Matrix.updateCol (correctorMatrix n m s) i (force n)) (by
      intro j k
      by_cases he : k=i
      · subst k
        simpa only [Matrix.updateCol_self] using (analyticAt_const (v := force n j) (x := (0:ℝ)))
      · simpa only [Matrix.updateCol_ne he] using matrix_entry_analytic n m j k)
  have hnz : (correctorMatrix n m 0).det ≠ 0 := by
    rw [correctorMatrix_det_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr (Ne.symm (hm j)))
  have hrat := hnum.div hden hnz
  apply hrat.congr
  filter_upwards [correctorMatrix_locally_nonsingular n m hm] with s hs
  have h := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer (correctorMatrix n m s) (force n) hs) i
  rw [Matrix.cramer_apply] at h
  change ((correctorMatrix n m s).det) * analyticCandidate n m s i =
     ((correctorMatrix n m s).updateCol i (force n)).det at h
  exact (div_eq_iff (isUnit_iff_ne_zero.mp hs)).mpr (by rw [mul_comm]; exact h.symm)


noncomputable def jet (f : ℝ → ℝ) (r : ℕ) : ℝ :=
  iteratedDeriv r f 0 / (r.factorial:ℝ)

theorem jet_product (f g : ℝ → ℝ) (r : ℕ)
    (hf : ContDiffAt ℝ r f 0) (hg : ContDiffAt ℝ r g 0) :
    jet (fun s => f s*g s) r =
      ∑ a ∈ Finset.range (r+1), jet f a * jet g (r-a) := by
  unfold jet
  rw [iteratedDeriv_fun_mul hf hg]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have har : a ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  have hfac : ((r.choose a : ℕ) : ℝ) * (a.factorial:ℝ) * ((r-a).factorial:ℝ) =
      (r.factorial:ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial har
  have h1 : (a.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((r-a).factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : (r.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h1,h2,h3]
  linear_combination (iteratedDeriv a f 0 * iteratedDeriv (r-a) g 0) * hfac

theorem jet_sum {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℝ) (r : ℕ)
    (hf : ∀ j ∈ I, ContDiffAt ℝ r (f j) 0) :
    jet (fun s => ∑ j ∈ I, f j s) r = ∑ j ∈ I, jet (f j) r := by
  simp only [jet, iteratedDeriv_fun_sum hf, div_eq_mul_inv, Finset.sum_mul]

theorem jet_constant (c : ℝ) (r : ℕ) :
    jet (fun _ => c) r = if r=0 then c else 0 := by
  cases r with
  | zero => simp [jet]
  | succ r => simp [jet, iteratedDeriv_const]

noncomputable def kernelPoly (j i : ℕ) : Polynomial ℝ :=
  ∑ a ∈ Finset.range (j+2), C (((j+1).choose a : ℝ)*((i+a).choose j : ℝ))*X^a

theorem kernelPoly_eval (j i : ℕ) :
    (kernelPoly j i).eval = matrixKernel j i := by
  funext s
  unfold kernelPoly matrixKernel
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem kernelPoly_coeff (j i a : ℕ) :
    (kernelPoly j i).coeff a = ((j+1).choose a : ℝ)*((i+a).choose j : ℝ) := by
  unfold kernelPoly
  simp only [Polynomial.finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x hx hxa; simp [Ne.symm hxa]
  · intro ha
    have hnot : ¬a < j+2 := fun h => ha (Finset.mem_range.mpr h)
    have hh : j+1 < a := by omega
    simp [Nat.choose_eq_zero_of_lt hh]

theorem jet_kernel (j i a : ℕ) :
    jet (matrixKernel j i) a = ((j+1).choose a : ℝ)*((i+a).choose j : ℝ) := by
  rw [← kernelPoly_eval j i]
  unfold jet
  rw [eval_taylor, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    kernelPoly_coeff]



theorem jet_matrix (n : ℕ) (m : ℕ → ℝ) (i j : Fin n) (r : ℕ) :
    jet (fun s => correctorMatrix n m s i j) r =
      (if r = 0 then (if i=j then 1 else 0) else 0) -
      m j.val * ((j.val+1).choose r : ℝ) * ((i.val+r).choose j.val : ℝ) := by
  have hk : ContDiffAt ℝ r (matrixKernel j.val i.val) 0 := by
    rw [← kernelPoly_eval]
    exact (eval_smooth _ r).contDiffAt
  unfold correctorMatrix
  unfold jet
  rw [iteratedDeriv_fun_sub contDiffAt_const (contDiffAt_const.mul hk),
    iteratedDeriv_const_mul_field, sub_div]
  change jet (fun _ => if i=j then 1 else 0) r - _ = _
  rw [jet_constant]
  simp only [mul_div_assoc]
  change _ - m j.val * jet (matrixKernel j.val i.val) r = _
  rw [jet_kernel]
  ring

theorem actual_jet_convolution (n : ℕ) (m : ℕ → ℝ)
    (hm : ∀ i : Fin n, m i.val ≠ 1) (i : Fin n) (r : ℕ) :
    (∑ j : Fin n, ∑ a ∈ Finset.range (r+1),
      ((if a = 0 then (if i=j then 1 else 0) else 0) -
        m j.val * ((j.val+1).choose a : ℝ) * ((i.val+a).choose j.val : ℝ)) *
      jet (fun s => analyticCandidate n m s j) (r-a)) =
      (if r=0 then force n i else 0) := by
  have hM j : ContDiffAt ℝ r (fun s => correctorMatrix n m s i j) 0 :=
    (matrix_entry_analytic n m i j).contDiffAt
  have hD j : ContDiffAt ℝ r (fun s => analyticCandidate n m s j) 0 :=
    (corrector_analytic n m hm j).contDiffAt
  have he : (fun s : ℝ => ∑ j : Fin n, correctorMatrix n m s i j * analyticCandidate n m s j)
      =ᶠ[𝓝 0] (fun _ => force n i) := by
    filter_upwards [analyticCandidate_solves n m hm] with s hs
    exact congrFun hs i
  have hj : jet (fun s : ℝ => ∑ j : Fin n,
      correctorMatrix n m s i j * analyticCandidate n m s j) r =
      jet (fun _ => force n i) r := by
    unfold jet
    rw [he.iteratedDeriv_eq r]
  rw [jet_sum _ _ _ (fun j _ => (hM j).mul (hD j)), jet_constant] at hj
  simp_rw [jet_product _ _ r (hM _) (hD _), jet_matrix] at hj
  exact hj



theorem actual_jet_row (n : ℕ) (m : ℕ → ℝ) (hm : ∀ i : Fin n, m i.val ≠ 1)
    (i : Fin n) (r : ℕ) :
    jet (fun s => analyticCandidate n m s i) r = (if r=0 then force n i else 0) +
      ∑ j : Fin n, ∑ a ∈ Finset.range (r+1),
        m j.val * ((j.val+1).choose a : ℝ) * ((i.val+a).choose j.val : ℝ) *
        jet (fun s => analyticCandidate n m s j) (r-a) := by
  have h := actual_jet_convolution n m hm i r
  simp only [sub_mul, Finset.sum_sub_distrib] at h
  have hδ : (∑ j : Fin n, ∑ a ∈ Finset.range (r+1),
      (if a=0 then (if i=j then 1 else 0) else 0) *
        jet (fun s => analyticCandidate n m s j) (r-a)) =
        jet (fun s => analyticCandidate n m s i) r := by
    simp_rw [Finset.sum_range_succ']
    simp [ite_mul]
  rw [hδ] at h
  linarith


theorem actual_jet_triangular (n : ℕ) (m : ℕ → ℝ) (hm : ∀ i : Fin n, m i.val ≠ 1)
    (i : Fin n) (r : ℕ) :
    (1-m i.val) * jet (fun s => analyticCandidate n m s i) r =
      (if r=0 then force n i else 0) +
      (∑ j ∈ Finset.univ.erase i, m j.val * (i.val.choose j.val : ℝ) *
        jet (fun s => analyticCandidate n m s j) r) +
      ∑ a ∈ Finset.range r, ∑ j : Fin n,
        m j.val * ((j.val+1).choose (a+1) : ℝ) * ((i.val+(a+1)).choose j.val : ℝ) *
        jet (fun s => analyticCandidate n m s j) (r-(a+1)) := by
  have h := actual_jet_row n m hm i r
  rw [Finset.sum_comm, Finset.sum_range_succ'] at h
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero, Nat.sub_zero] at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      Nat.choose_self, Nat.cast_one, mul_one] at h
  linear_combination h

noncomputable abbrev dJet (n : ℕ) (m : ℕ → ℝ) (i : Fin n) (r : ℕ) : ℝ :=
  jet (fun s => analyticCandidate n m s i) r

theorem actual_jet_nonneg (n : ℕ) (m : ℕ → ℝ)
    (hm : ∀ i : Fin n, 0 ≤ m i.val ∧ m i.val < 1) :
    ∀ r (i : Fin n), 0 ≤ dJet n m i r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r hR =>
    intro i
    induction i using WellFoundedLT.induction with
    | ind i hI =>
      apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (hm i).2)
      rw [actual_jet_triangular n m (fun j => ne_of_lt (hm j).2) i r]
      refine add_nonneg (add_nonneg ?_ ?_) ?_
      · split
        · unfold force; positivity
        · exact le_rfl
      · apply Finset.sum_nonneg
        intro j hj
        have hne := (Finset.mem_erase.mp hj).1
        rcases lt_or_gt_of_ne hne with hj' | hj'
        · exact mul_nonneg (mul_nonneg (hm j).1 (by positivity)) (hI j hj')
        · have hlt : i.val < j.val := hj'
          simp [Nat.choose_eq_zero_of_lt hlt]
      · apply Finset.sum_nonneg
        intro a ha
        apply Finset.sum_nonneg
        intro j _
        have har : a<r := Finset.mem_range.mp ha
        exact mul_nonneg (mul_nonneg (mul_nonneg (hm j).1 (by positivity)) (by positivity))
          (hR (r-(a+1)) (by omega) j)

theorem actual_jet_constant_pos (n : ℕ) (m : ℕ → ℝ)
    (hm : ∀ i : Fin n, 0 ≤ m i.val ∧ m i.val < 1) (i : Fin n) :
    0 < dJet n m i 0 := by
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr (hm i).2.le)
  rw [actual_jet_triangular n m (fun j => ne_of_lt (hm j).2) i 0]
  simp only [ite_true, Finset.range_zero, Finset.sum_empty, add_zero]
  refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun j _ => ?_)
  · unfold force
    exact one_div_pos.mpr (by exact_mod_cast Nat.succ_pos i.val)
  · exact mul_nonneg (mul_nonneg (hm j).1 (by positivity)) (actual_jet_nonneg n m hm 0 j)



theorem jet_power (k r : ℕ) : jet (fun s : ℝ => s^k) r = if r=k then 1 else 0 := by
  unfold jet
  rw [iteratedDeriv_fun_pow_zero, Nat.cast_ite]
  by_cases h : r=k
  · subst r; simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  · simp [h]

noncomputable def signedB (n : ℕ) (m : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑ j : Fin n, m j.val * (s^(j.val+1)*analyticCandidate n m s j)

theorem signedB_is_physical {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) (n : ℕ) (s : ℝ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ) :
    signedB n (moments μ A) s =
      -rawOrigResidual μ A n (analyticCandidate n (moments μ A) s) (-s) 0 := by
  rw [orig_center_eq_mean]
  unfold origCorrector
  rw [integral_neg, neg_neg]
  simp only [mul_neg, neg_neg]
  rw [corrector_integral _ _ _ _ _ hA]
  unfold signedB
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem signedB_jet (n : ℕ) (m : ℕ → ℝ)
    (hm : ∀ i : Fin n, m i.val ≠ 1) (r : ℕ) :
    jet (signedB n m) r =
      ∑ j : Fin n, if j.val+1 ≤ r then m j.val * dJet n m j (r-(j.val+1)) else 0 := by
  have hi : ContDiff ℝ r (fun s : ℝ => s) := contDiff_id
  have hc (j : Fin n) : ContDiffAt ℝ r (fun s => analyticCandidate n m s j) 0 :=
    (corrector_analytic n m hm j).contDiffAt
  unfold signedB
  rw [jet_sum _ _ _ (fun j _ => contDiffAt_const.mul ((hi.pow _).contDiffAt.mul (hc j)))]
  apply Finset.sum_congr rfl
  intro j hj
  have hsc (f : ℝ → ℝ) : jet (fun s => m j.val * f s) r = m j.val * jet f r := by
    simp only [jet, iteratedDeriv_const_mul_field, mul_div_assoc]
  rw [hsc, jet_product _ _ r (hi.pow _).contDiffAt (hc j)]
  simp_rw [jet_power]
  by_cases ht : j.val+1 ≤ r
  · rw [Finset.sum_eq_single (j.val+1)]
    · simp [ht]
    · intro a ha hne; simp [hne]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · rw [Finset.sum_eq_zero]
    · simp [ht]
    · intro a ha
      have hh := Finset.mem_range.mp ha
      simp [show a ≠ j.val+1 by omega]

theorem signedB_jet_pos (n : ℕ) (m : ℕ → ℝ)
    (hm : ∀ i : Fin n, 0 < m i.val ∧ m i.val < 1) (r : ℕ) (hr : r < n) :
    0 < jet (signedB n m) (r+1) := by
  have hm' (i : Fin n) : 0 ≤ m i.val ∧ m i.val < 1 := ⟨(hm i).1.le,(hm i).2⟩
  rw [signedB_jet n m (fun i => ne_of_lt (hm i).2)]
  let i : Fin n := ⟨r,hr⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  apply add_pos_of_nonneg_of_pos
  · apply Finset.sum_nonneg
    intro j hj
    split
    · exact mul_nonneg (hm j).1.le (actual_jet_nonneg n m hm' _ j)
    · exact le_rfl
  · simp only [i, le_refl, ite_true, Nat.sub_self]
    exact mul_pos (hm i).1 (actual_jet_constant_pos n m hm' i)



theorem physicalB_alternating {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) (n : ℕ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, 0 < moments μ A i.val ∧ moments μ A i.val < 1)
    (r : ℕ) (hr : r < n) :
    ∃ c : ℝ, 0 < c ∧
      jet (fun t => rawOrigResidual μ A n (analyticCandidate n (moments μ A) (-t)) t 0) (r+1)
        = (-1:ℝ)^r*c := by
  refine ⟨jet (signedB n (moments μ A)) (r+1), signedB_jet_pos n _ hm r hr, ?_⟩
  have he : (fun t => rawOrigResidual μ A n (analyticCandidate n (moments μ A) (-t)) t 0) =
      fun t => -signedB n (moments μ A) (-t) := by
    funext t
    rw [signedB_is_physical _ _ _ _ hA, neg_neg, neg_neg]
  rw [he]
  unfold jet
  rw [iteratedDeriv_fun_neg, iteratedDeriv_comp_neg, neg_zero]
  simp only [smul_eq_mul, pow_succ]
  ring


def liftBefore {n : ℕ} (i : Fin n) (j : Fin i.val) : Fin n :=
  ⟨j.val, j.isLt.trans i.isLt⟩

theorem lower_terms_lift (n : ℕ) (i : Fin n) (f : Fin n → ℝ) :
    (∑ j ∈ Finset.univ.erase i, (i.val.choose j.val : ℝ)*f j) =
    ∑ j : Fin i.val, (i.val.choose j.val : ℝ) * f (liftBefore i j) := by
  classical
  let L : Finset (Fin n) := Finset.univ.filter (fun j => j < i)
  have hsub : L ⊆ Finset.univ.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨ne_of_lt ((Finset.mem_filter.mp hj).2),Finset.mem_univ _⟩
  have hs : (∑ j ∈ L, (i.val.choose j.val : ℝ)*f j) =
      ∑ j ∈ Finset.univ.erase i, (i.val.choose j.val : ℝ)*f j := by
    apply Finset.sum_subset hsub
    intro j hj hnot
    have hni := (Finset.mem_erase.mp hj).1
    have hnot' : ¬j < i := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hlt' : i < j := lt_of_le_of_ne (le_of_not_gt hnot') (Ne.symm hni)
    have hlt : i.val < j.val := hlt'
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [← hs]
  symm
  apply Finset.sum_bij (fun j _ => liftBefore i j)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro j hj j' hj' he
    apply Fin.ext
    exact congrArg (fun x : Fin n => x.val) he
  · intro j hj
    have h : j.val < i.val := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.val,h⟩, Finset.mem_univ _, rfl⟩
  · intro j hj; rfl

noncomputable def explicitCoefficient (n : ℕ) (m : ℕ → ℝ) (r : ℕ) (i : Fin n) : ℝ :=
    ((if r=0 then force n i else 0) +
      (∑ j : Fin i.val, (i.val.choose j.val : ℝ) * (m j.val *
        explicitCoefficient n m r (liftBefore i j))) +
      ∑ a : Fin r, ∑ j : Fin n,
        m j.val * ((j.val+1).choose (a.val+1) : ℝ) * ((i.val+(a.val+1)).choose j.val : ℝ) *
        explicitCoefficient n m (r-(a.val+1)) j)/(1-m i.val)
termination_by (r, i.val)
decreasing_by
  · exact Prod.Lex.right _ j.isLt
  · exact Prod.Lex.left _ _ (by have hh := a.isLt; omega)

theorem jet_matches_explicit (n : ℕ) (m : ℕ → ℝ) (hm : ∀ i : Fin n, m i.val ≠ 1) :
    ∀ r i, dJet n m i r = explicitCoefficient n m r i := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r hR =>
    intro i
    induction i using WellFoundedLT.induction with
    | ind i hI =>
      apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm (hm i)))
      conv_rhs => rw [explicitCoefficient, mul_comm (1-m i.val),
        div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm (hm i)))]
      rw [actual_jet_triangular n m hm i r]
      have hswap (j : Fin n) :
          m j.val * (i.val.choose j.val : ℝ)*dJet n m j r =
          (i.val.choose j.val : ℝ)*(m j.val*dJet n m j r) := by ring
      simp only [hswap]
      rw [lower_terms_lift n i (fun j => m j.val*dJet n m j r)]
      rw [Fin.sum_univ_eq_sum_range (fun a => ∑ j : Fin n,
        m j.val * ((j.val+1).choose (a+1) : ℝ) * ((i.val+(a+1)).choose j.val : ℝ) *
        explicitCoefficient n m (r-(a+1)) j) r]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [← hI (liftBefore i j) j.isLt]
        rfl
      · apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro j hj
        have hh := Finset.mem_range.mp ha
        change _ * dJet n m j (r-(a+1)) = _
        rw [hR (r-(a+1)) (by omega) j]



theorem explicit_depends_on_prefix (n : ℕ) (m m' : ℕ → ℝ)
    (b : ℕ) (h : ∀ j ≤ b, m j = m' j) :
    ∀ r (i : Fin n), i.val+r ≤ b →
      explicitCoefficient n m r i = explicitCoefficient n m' r i := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r hR =>
    intro i
    induction i using WellFoundedLT.induction with
    | ind i hI =>
      intro hi
      conv_lhs => rw [explicitCoefficient]
      conv_rhs => rw [explicitCoefficient]
      rw [h i.val (by omega)]
      congr 1
      congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hjv := j.isLt
        rw [h j.val (by omega)]
        rw [hI (liftBefore i j) hjv (by change j.val+r≤b; omega)]
      · apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro j hj
        have ha' := a.isLt
        by_cases hz : i.val+(a.val+1) < j.val
        · simp [Nat.choose_eq_zero_of_lt hz]
        · rw [h j.val (by omega), hR (r-(a.val+1)) (by omega) j (by omega)]

theorem signedB_jet_prefix (n : ℕ) (m m' : ℕ → ℝ)
    (hm : ∀ i : Fin n, m i.val ≠ 1) (hm' : ∀ i : Fin n, m' i.val ≠ 1)
    (r : ℕ) (h : ∀ j < r, m j = m' j) :
    jet (signedB n m) r = jet (signedB n m') r := by
  rw [signedB_jet n m hm, signedB_jet n m' hm']
  apply Finset.sum_congr rfl
  intro j hj
  split
  next hjr =>
    rw [h j.val (by omega), jet_matches_explicit _ _ hm, jet_matches_explicit _ _ hm']
    rw [explicit_depends_on_prefix n m m' (r-1)
      (fun j hj => h j (by omega)) (r-(j.val+1)) j (by omega)]
  next => rfl

end ExcursionTaylorBridge
