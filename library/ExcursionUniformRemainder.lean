module

public import ExcursionPhysicalCorrector
public import ExcursionLogRemainderFTC
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology
namespace ExcursionUniformRemainder
open ExcursionTaylorBridge

theorem coeff_local_bound (n : ℕ) (m : ℕ → ℝ) (hm : ∀ i : Fin n, m i.val ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ j : Fin n, |analyticCandidate n m (-t) j| ≤ C := by
  let c (j : Fin n) : ℝ := |analyticCandidate n m 0 j|+1
  have hc (j : Fin n) :
      ∀ᶠ t : ℝ in 𝓝 0, |analyticCandidate n m (-t) j| ≤ c j := by
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
      simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
    have ht' := (corrector_analytic n m hm j).continuousAt.tendsto.comp hneg
    have ht : Tendsto (fun t : ℝ => |analyticCandidate n m (-t) j|) (𝓝 0)
        (𝓝 |analyticCandidate n m 0 j|) := by
      exact continuous_abs.continuousAt.tendsto.comp ht'
    exact (ht.eventually (gt_mem_nhds (by dsimp [c]; linarith))).mono (fun _ hx => hx.le)
  refine ⟨∑ j, c j, Finset.sum_nonneg (fun j _ => by dsimp [c]; positivity), ?_⟩
  filter_upwards [Filter.eventually_all.2 hc] with t ht j
  exact (ht j).trans (Finset.single_le_sum (fun k _ => by dsimp [c]; positivity) (Finset.mem_univ j))

theorem original_rational_form {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (t y : ℝ) :
    ExcursionPhysicalCorrector.R μ A n t y =
      Real.log (1+y) + (∑ j : Fin n,
        -analyticCandidate n (moments μ A) (-t) j *
          (moments μ A j.val * (-(t+y)/(1+y))^(j.val+1) - (-y)^(j.val+1))) -
        ExcursionPhysicalCorrector.B μ A n t := by
  have ha (ω : Ω) : -(A ω * ((t+y)/(1+y))) = A ω * ((-t + -y)/(1 - -y)) := by
    rw [← neg_add, sub_neg_eq_add, neg_div, mul_neg]
  unfold ExcursionPhysicalCorrector.R ExcursionPhysicalCorrector.H
  simp only [ha, integral_neg]
  rw [corrector_integral _ _ _ _ _ hA]
  unfold corrector
  simp only [← neg_add, sub_neg_eq_add]
  have hs :
      (∑ j : Fin n, -analyticCandidate n (moments μ A) (-t) j *
         (moments μ A j.val * (-(t+y)/(1+y))^(j.val+1) - (-y)^(j.val+1))) =
      -(∑ j : Fin n, analyticCandidate n (moments μ A) (-t) j *
         (moments μ A j.val * (-(t+y)/(1+y))^(j.val+1))) +
        ∑ j : Fin n, analyticCandidate n (moments μ A) (-t) j * (-y)^(j.val+1) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hs]
  ring

theorem norm_H_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (t C y : ℝ) (_hC : 0 ≤ C)
    (hc : ∀ j : Fin n, |analyticCandidate n (moments μ A) (-t) j| ≤ C) :
    |ExcursionPhysicalCorrector.H μ A n t y| ≤ ∑ j : Fin n, C*|y|^(j.val+1) := by
  unfold ExcursionPhysicalCorrector.H corrector
  rw [abs_neg]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum (fun j _ => by
    rw [abs_mul, abs_pow, abs_neg]
    exact mul_le_mul_of_nonneg_right (hc j) (pow_nonneg (abs_nonneg _) _))

theorem B_bounded_small_t {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (t C : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) (hC : 0 ≤ C)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hc : ∀ j : Fin n, |analyticCandidate n (moments μ A) (-t) j| ≤ C) :
    |ExcursionPhysicalCorrector.B μ A n t| ≤ ∑ j : Fin n, C*|moments μ A j.val| := by
  unfold ExcursionPhysicalCorrector.B ExcursionPhysicalCorrector.H
  simp only [← mul_neg, integral_neg, abs_neg]
  rw [corrector_integral _ _ _ _ _ hA]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [abs_mul, abs_mul, abs_pow, abs_neg]
  have hh : |t| ≤ 1 := abs_le.mpr ht
  have hpow : |t|^(j.val+1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hh
  exact (mul_le_mul_of_nonneg_right (hc j) (mul_nonneg (abs_nonneg _) (by positivity))).trans
    (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) hC)

theorem actual_far_tail_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝 0,
      ∀ y ≥ 1, |ExcursionPhysicalCorrector.R μ A n t y| ≤ C*(1+y^n+Real.log (1+y)) := by
  obtain ⟨D,hD,hd⟩ := coeff_local_bound n (moments μ A) hm
  let M := ∑ j : Fin n, D*|moments μ A j.val|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => mul_nonneg hD (abs_nonneg _))
  refine ⟨1+2*M+n*D, by positivity, ?_⟩
  have ht : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Icc (-1:ℝ) 1 :=
    mem_of_superset (Ioo_mem_nhds (by norm_num) (by norm_num)) Ioo_subset_Icc_self
  filter_upwards [ht,hd] with t ht hc y hy
  have hl : 0 ≤ Real.log (1+y) := Real.log_nonneg (by linarith)
  have hratio : |(-(t+y)/(1+y))| ≤ 1 := by
    have hd : 0 < 1+y := by linarith
    rw [abs_div, abs_of_pos hd, abs_neg, div_le_iff₀ hd, one_mul, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  rw [original_rational_form μ A n hA]
  have hsum : |(∑ j : Fin n, -analyticCandidate n (moments μ A) (-t) j *
      (moments μ A j.val * (-(t+y)/(1+y))^(j.val+1) - (-y)^(j.val+1)))| ≤ M+n*D*y^n := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have he :
        M+n*D*y^n = ∑ j : Fin n, (D*|moments μ A j.val|+D*y^n) := by
      simp [M, Finset.sum_add_distrib, mul_assoc]
    rw [he]
    apply Finset.sum_le_sum
    intro j hj
    rw [abs_mul, abs_neg]
    have htri : |moments μ A j.val * (-(t+y)/(1+y))^(j.val+1) - (-y)^(j.val+1)| ≤
        |moments μ A j.val|+y^n := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_pow, abs_pow, abs_neg, abs_of_nonneg (by linarith : 0 ≤ y)]
      exact add_le_add
        (by simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hratio) (abs_nonneg _))
        (pow_le_pow_right₀ hy (Nat.succ_le_of_lt j.isLt))
    calc
      _ ≤ D*(|moments μ A j.val|+y^n) :=
        mul_le_mul (hc j) htri (abs_nonneg _) hD
      _ = _ := by ring
  have hB := B_bounded_small_t μ A n t D ht hD hA hc
  have htri := abs_sub (Real.log (1+y) + (∑ j : Fin n,
        -analyticCandidate n (moments μ A) (-t) j *
          (moments μ A j.val * (-(t+y)/(1+y))^(j.val+1) - (-y)^(j.val+1))))
      (ExcursionPhysicalCorrector.B μ A n t)
  have hadd := abs_add_le (Real.log (1+y)) (∑ j : Fin n,
        -analyticCandidate n (moments μ A) (-t) j *
          (moments μ A j.val * (-(t+y)/(1+y))^(j.val+1) - (-y)^(j.val+1)))
  rw [abs_of_nonneg hl] at hadd
  have hnn : 0 ≤ y^n := by positivity
  have hnD : 0 ≤ (n:ℝ)*D := by positivity
  dsimp [M] at hsum ⊢
  dsimp [M] at hM
  nlinarith only [htri,hadd,hsum,hB,hl,hnn,hnD,hM,
    mul_nonneg hM hnn, mul_nonneg hM hl, mul_nonneg hnD hl]


theorem repeated_mvt (n : ℕ) (F : ℕ → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hD : ∀ j < n, ∀ y ∈ Icc (0:ℝ) 1, HasDerivAt (F j) (F (j+1) y) y)
    (h0 : ∀ j < n, F j 0 = 0)
    (hB : ∀ y ∈ Icc (0:ℝ) 1, |F n y| ≤ C) :
    ∀ y ∈ Icc (0:ℝ) 1, |F 0 y| ≤ C*y^n := by
  induction n generalizing F with
  | zero => simpa using hB
  | succ n ih =>
      have hi := ih (fun j => F (j+1)) (fun j hj => hD (j+1) (by omega))
        (fun j hj => h0 (j+1) (by omega)) hB
      intro y hy
      by_cases hz : y=0
      · subst y
        simp [h0 0 (by omega)]
      have hy0 : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hz)
      obtain ⟨c,hc,hd⟩ := exists_hasDerivAt_eq_slope (F 0) (F 1) hy0
        (fun x hx => (hD 0 (by omega) x ⟨hx.1,hx.2.trans hy.2⟩).continuousAt.continuousWithinAt)
        (fun x hx => hD 0 (by omega) x ⟨hx.1.le,hx.2.le.trans hy.2⟩)
      rw [h0 0 (by omega), sub_zero, sub_zero] at hd
      have he : F 0 y = F 1 c*y := by
        symm
        exact (eq_div_iff hy0.ne').mp hd
      rw [he,abs_mul,abs_of_pos hy0,pow_succ,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((hi c ⟨hc.1.le,hc.2.le.trans hy.2⟩).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.1.le hc.2.le _) hC)) hy0.le


private theorem strip_open : IsOpen (Ioi (-1:ℝ)) := isOpen_Ioi

theorem strip_deriv_continuous {f : ℝ → ℝ} (r : ℕ)
    (hf : ContDiffOn ℝ ⊤ f (Ioi (-1:ℝ))) :
    ContinuousOn (iteratedDeriv r f) (Ioi (-1:ℝ)) :=
  (hf.continuousOn_iteratedDerivWithin (by simp) strip_open.uniqueDiffOn).congr
    (iteratedDerivWithin_of_isOpen strip_open).symm

theorem strip_hasDeriv {f : ℝ → ℝ} (r : ℕ)
    (hf : ContDiffOn ℝ ⊤ f (Ioi (-1:ℝ))) {y : ℝ} (hy : -1 < y) :
    HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r+1) f y) y := by
  have h := (hf.differentiableOn_iteratedDerivWithin (by simp) strip_open.uniqueDiffOn).congr
    (iteratedDerivWithin_of_isOpen (n := r) (f := f) strip_open).symm
  rw [iteratedDeriv_succ]
  exact (h.differentiableAt (strip_open.mem_nhds hy)).hasDerivAt

theorem compact_deriv_bound {f : ℝ → ℝ} (r : ℕ)
    (hf : ContDiffOn ℝ ⊤ f (Ioi (-1:ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Icc (0:ℝ) 1, |iteratedDeriv r f y| ≤ C := by
  have hsub : Icc (0:ℝ) 1 ⊆ Ioi (-1:ℝ) := fun y hy => by
    have hh := hy.1
    change -1 < y
    linarith
  have hc := ((strip_deriv_continuous r hf).mono hsub).abs
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max 0 C, le_max_left _ _, fun y hy => ?_⟩
  exact (hC ⟨y,hy,rfl⟩).trans (le_max_right _ _)

theorem strip_remainder_of_top_bound {f : ℝ → ℝ} (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ ⊤ f (Ioi (-1:ℝ)))
    (h0 : ∀ j ≤ n, iteratedDeriv j f 0 = 0)
    (hB : ∀ y ∈ Icc (0:ℝ) 1, |iteratedDeriv (n+2) f y| ≤ C) :
    ∀ y ∈ Icc (0:ℝ) 1, |f y - jet f (n+1)*y^(n+1)| ≤ C*y^(n+2) := by
  let c := jet f (n+1)
  let g : ℝ → ℝ := fun y => f y-c*y^(n+1)
  have hs : ContDiffOn ℝ ⊤ g (Ioi (-1:ℝ)) :=
    hf.sub (contDiffOn_const.mul ((contDiff_id.pow _).contDiffOn))
  have hform (j : ℕ) (y : ℝ) (hy : -1 < y) :
      iteratedDeriv j g y = iteratedDeriv j f y - c*iteratedDeriv j (fun y : ℝ => y^(n+1)) y := by
    have hfy : ContDiffAt ℝ j f y := ((hf.contDiffAt (strip_open.mem_nhds hy)).of_le le_top)
    have hcy : ContDiffAt ℝ j (fun z : ℝ => c*z^(n+1)) y :=
      contDiffAt_const.mul ((contDiff_id.pow _).contDiffAt)
    unfold g
    rw [iteratedDeriv_fun_sub hfy hcy,
      iteratedDeriv_const_mul_field]
  have hZ : ∀ j < n+2, iteratedDeriv j g 0 = 0 := by
    intro j hj
    rw [hform _ _ (by norm_num), iteratedDeriv_fun_pow_zero]
    by_cases he : j=n+1
    · subst j
      simp only [↓reduceIte]
      unfold c jet
      field_simp
      ring
    · have hj' : j ≤ n := by omega
      simp [he, h0 j hj']
  have htop (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      iteratedDeriv (n+2) g y = iteratedDeriv (n+2) f y := by
    rw [hform _ _ (by linarith [hy.1]), iteratedDeriv_pow]
    simp
  have h := repeated_mvt (n+2) (fun j => iteratedDeriv j g) C hC
    (fun j _ y hy => strip_hasDeriv j hs (by linarith [hy.1])) hZ
    (fun y hy => by rw [htop y hy]; exact hB y hy)
  simpa only [iteratedDeriv_zero, g, c] using h


structure UniformDeriv (r : ℕ) (f : ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ t, ContDiffOn ℝ ⊤ (f t) (Ioi (-1:ℝ))
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ Icc (0:ℝ) 1,
    |iteratedDeriv r (f t) y| ≤ C

theorem UniformDeriv.fixed (r : ℕ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ ⊤ f (Ioi (-1:ℝ))) :
    UniformDeriv r (fun _ => f) := by
  obtain ⟨C,hC,h⟩ := compact_deriv_bound r hf
  exact ⟨fun _ => hf, C,hC,.of_forall (fun _ => h)⟩

theorem UniformDeriv.add {r : ℕ} {f g : ℝ → ℝ → ℝ}
    (hf : UniformDeriv r f) (hg : UniformDeriv r g) :
    UniformDeriv r (fun t y => f t y + g t y) := by
  obtain ⟨C,hC,h⟩ := hf.bounded
  obtain ⟨D,hD,h'⟩ := hg.bounded
  refine ⟨fun t => (hf.smooth t).add (hg.smooth t), C+D, add_nonneg hC hD, ?_⟩
  filter_upwards [h,h'] with t ht ht' y hy
  have hny : Ioi (-1:ℝ) ∈ 𝓝 y := strip_open.mem_nhds (show -1<y by linarith [hy.1])
  rw [iteratedDeriv_fun_add (((hf.smooth t).contDiffAt hny).of_le le_top)
    (((hg.smooth t).contDiffAt hny).of_le le_top)]
  exact (abs_add_le _ _).trans (add_le_add (ht y hy) (ht' y hy))

theorem UniformDeriv.scale {r : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : UniformDeriv r f) (c : ℝ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hc : ∀ᶠ t in 𝓝 (0:ℝ), |c t| ≤ D) :
    UniformDeriv r (fun t y => c t*f t y) := by
  obtain ⟨C,hC,h⟩ := hf.bounded
  refine ⟨fun t => contDiffOn_const.mul (hf.smooth t), D*C, mul_nonneg hD hC, ?_⟩
  filter_upwards [h,hc] with t ht ht' y hy
  rw [iteratedDeriv_const_mul_field, abs_mul]
  exact mul_le_mul ht' (ht y hy) (abs_nonneg _) hD

theorem UniformDeriv.sub {r : ℕ} {f g : ℝ → ℝ → ℝ}
    (hf : UniformDeriv r f) (hg : UniformDeriv r g) :
    UniformDeriv r (fun t y => f t y-g t y) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (fun _ => -1)
    (D := 1) zero_le_one (.of_forall fun _ => by simp))

theorem UniformDeriv.finset_sum {ι : Type*} {r : ℕ} (s : Finset ι) (f : ι → ℝ → ℝ → ℝ)
    (hf : ∀ i ∈ s, UniformDeriv r (f i)) : UniformDeriv r (fun t y => ∑ i ∈ s, f i t y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UniformDeriv.fixed r (fun _ => 0) contDiffOn_const
  | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using
        (hf i (Finset.mem_insert_self ..)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem ratio_pow_uniform (r k : ℕ) :
    UniformDeriv r (fun t y => (-(t+y)/(1+y))^k) := by
  let g (i : ℕ) (y : ℝ) := y^(k-i)/(1+y)^k
  have hg (i : ℕ) : ContDiffOn ℝ ⊤ (g i) (Ioi (-1:ℝ)) :=
    ((contDiff_id.pow _).contDiffOn).div (((contDiff_const.add contDiff_id).pow _).contDiffOn)
      (fun y hy => pow_ne_zero _ (by linarith [show -1 < y from hy]))
  let c (i : ℕ) (t : ℝ) := (-1:ℝ)^k * (k.choose i : ℝ) * t^i
  have hc (i : ℕ) : ∀ᶠ t : ℝ in 𝓝 0, |c i t| ≤ (k.choose i : ℝ) := by
    filter_upwards [mem_of_superset (Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num)
      (show (0:ℝ)<1 by norm_num)) Ioo_subset_Icc_self] with t ht
    have ht' : |t| ≤ 1 := abs_le.2 ht
    dsimp [c]
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : 0 ≤ (k.choose i : ℝ))]
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) ht') (by positivity : 0 ≤ (k.choose i : ℝ))
  have h := UniformDeriv.finset_sum (Finset.range (k+1)) (fun i t y => c i t*g i y)
    (fun i _ => (UniformDeriv.fixed r (g i) (hg i)).scale (c i) (by positivity) (hc i))
  have he : (fun t y : ℝ => (-(t+y)/(1+y))^k) = fun t y => ∑ i ∈ Finset.range (k+1), c i t*g i y := by
    funext t y
    rw [div_pow, neg_eq_neg_one_mul, mul_pow, add_pow, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => by dsimp [c,g]; ring)
  rwa [he]


theorem strip_log : ContDiffOn ℝ ⊤ (fun y : ℝ => Real.log (1+y)) (Ioi (-1:ℝ)) :=
  ((contDiff_const.add contDiff_id).contDiffOn).log (fun y hy => by
    have h : -1 < y := hy
    change (1:ℝ)+y ≠ 0
    linarith)

theorem UniformDeriv.const_y (r : ℕ) (hr : 0 < r) (f : ℝ → ℝ) :
    UniformDeriv r (fun t _ => f t) := by
  refine ⟨fun _ => contDiffOn_const, 0, le_rfl, .of_forall (fun t y hy => ?_)⟩
  rw [iteratedDeriv_const]
  simp [hr.ne']

theorem actual_uniform_deriv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n r : ℕ) (hr : 0 < r)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) :
    UniformDeriv r (ExcursionPhysicalCorrector.R μ A n) := by
  obtain ⟨C,hC,hc⟩ := coeff_local_bound n (moments μ A) hm
  let f (j : Fin n) (t y : ℝ) := -analyticCandidate n (moments μ A) (-t) j *
    (moments μ A j.val * (-(t+y)/(1+y))^(j.val+1) - (-y)^(j.val+1))
  have hf (j : Fin n) : UniformDeriv r (f j) := by
    have h₁ := (ratio_pow_uniform r (j.val+1)).scale (fun _ => moments μ A j.val)
      (D := |moments μ A j.val|) (abs_nonneg _) (.of_forall (fun _ => le_rfl))
    have h₂ := UniformDeriv.fixed r (fun y : ℝ => (-y)^(j.val+1))
      (((contDiff_id.neg).pow _).contDiffOn)
    exact (h₁.sub h₂).scale (fun t => -analyticCandidate n (moments μ A) (-t) j) hC
      (hc.mono (fun t ht => by simpa only [abs_neg] using ht j))
  have hsum := UniformDeriv.finset_sum Finset.univ f (fun j _ => hf j)
  have h := ((UniformDeriv.fixed r _ strip_log).add hsum).sub
    (UniformDeriv.const_y r hr (ExcursionPhysicalCorrector.B μ A n))
  have he : ExcursionPhysicalCorrector.R μ A n =
      fun t y => Real.log (1+y)+(∑ j : Fin n, f j t y)-ExcursionPhysicalCorrector.B μ A n t := by
    funext t y
    exact original_rational_form μ A n hA t y
  rw [he]
  exact h

theorem actual_integer_remainder {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝 0,
      ∀ y ∈ Icc (0:ℝ) 1,
        |ExcursionPhysicalCorrector.R μ A n t y -
          jet (ExcursionPhysicalCorrector.R μ A n t) (n+1)*y^(n+1)| ≤ C*y^(n+2) := by
  have h := actual_uniform_deriv μ A n (n+2) (by omega) hA hm
  obtain ⟨C,hC,hB⟩ := h.bounded
  refine ⟨C,hC,?_⟩
  filter_upwards [hB,ExcursionPhysicalCorrector.physical_cancellation μ A n hA hm] with t ht hc
  refine strip_remainder_of_top_bound n C hC (h.smooth t) ?_ ht
  intro j hj
  cases j with
  | zero => exact hc.1
  | succ j => exact hc.2 ⟨j, by omega⟩


theorem ratio_derivative_continuous_at_t (j i : ℕ) :
    Continuous (fun t : ℝ => iteratedDeriv (i+1) (fun y : ℝ => (-(t+y)/(1+y))^(j+1)) 0) := by
  have he (t : ℝ) :
      (fun y : ℝ => (-(t+y)/(1+y))^(j+1)) =
      (fun y : ℝ => ((-t + -y)/(1- -y))^(j+1)) := by
    funext y
    rw [← neg_add, sub_neg_eq_add]
  have hp : Continuous (fun t : ℝ => matrixKernel j i (-t)) := by
    unfold matrixKernel
    exact continuous_finsetSum _ (fun a _ => ((continuous_neg.pow _).mul continuous_const).mul continuous_const)
  have h (t : ℝ) :
      iteratedDeriv (i+1) (fun y : ℝ => (-(t+y)/(1+y))^(j+1)) 0 =
        (-1:ℝ)^(i+1) * ((i+1).factorial * matrixKernel j i (-t)) := by
    rw [he, iteratedDeriv_comp_neg (i+1) (fun u : ℝ => ((-t+u)/(1-u))^(j+1)) 0,
      neg_zero, fractional_kernel_actual j (i+1) i le_rfl]
    rfl
  simp only [h]
  exact continuous_const.mul (continuous_const.mul hp)

theorem actual_integer_coefficient_continuous {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) (n : ℕ)
    (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) :
    ContinuousAt (fun t : ℝ => jet (ExcursionPhysicalCorrector.R μ A n t) (n+1)) 0 := by
  let F (j : Fin n) (t y : ℝ) := -analyticCandidate n (moments μ A) (-t) j *
    (moments μ A j.val * (-(t+y)/(1+y))^(j.val+1) - (-y)^(j.val+1))
  have hD (j : Fin n) (t : ℝ) :
      iteratedDeriv (n+1) (F j t) 0 =
        -analyticCandidate n (moments μ A) (-t) j *
        (moments μ A j.val *
          iteratedDeriv (n+1) (fun y : ℝ => (-(t+y)/(1+y))^(j.val+1)) 0 -
          iteratedDeriv (n+1) (fun y : ℝ => (-y)^(j.val+1)) 0) := by
    have h₁ := (((ratio_pow_uniform (n+1) (j.val+1)).smooth t).contDiffAt
      (strip_open.mem_nhds (show (0:ℝ) ∈ Ioi (-1:ℝ) by norm_num))).of_le
      (show ((n+1:ℕ):WithTop ℕ∞) ≤ ⊤ from le_top)
    have h₂ : ContDiffAt ℝ (n+1:ℕ) (fun y : ℝ => (-y)^(j.val+1)) 0 :=
      (contDiff_id.neg.pow _).contDiffAt
    unfold F
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_sub (contDiffAt_const.mul h₁) h₂,
      iteratedDeriv_const_mul_field]
  have hFunc (t : ℝ) :
      ExcursionPhysicalCorrector.R μ A n t =
      (fun y => Real.log (1+y)+(∑ j : Fin n, F j t y)-ExcursionPhysicalCorrector.B μ A n t) := by
    funext y
    exact original_rational_form μ A n hA t y
  have hDer (t : ℝ) : iteratedDeriv (n+1) (ExcursionPhysicalCorrector.R μ A n t) 0 =
      iteratedDeriv (n+1) (fun y : ℝ => Real.log (1+y)) 0 +
        ∑ j : Fin n, iteratedDeriv (n+1) (F j t) 0 := by
    have hLog : ContDiffAt ℝ (n+1:ℕ) (fun y : ℝ => Real.log (1+y)) 0 :=
      (strip_log.contDiffAt (strip_open.mem_nhds (show (0:ℝ) ∈ Ioi (-1:ℝ) by norm_num))).of_le le_top
    have hFin (j : Fin n) : ContDiffAt ℝ (n+1:ℕ) (F j t) 0 := by
      have h₁ := (((ratio_pow_uniform (n+1) (j.val+1)).smooth t).contDiffAt
        (strip_open.mem_nhds (show (0:ℝ) ∈ Ioi (-1:ℝ) by norm_num))).of_le
        (show ((n+1:ℕ):WithTop ℕ∞) ≤ ⊤ from le_top)
      have h₂ : ContDiffAt ℝ (n+1:ℕ) (fun y : ℝ => (-y)^(j.val+1)) 0 :=
        (contDiff_id.neg.pow _).contDiffAt
      exact contDiffAt_const.mul ((contDiffAt_const.mul h₁).sub h₂)
    have hs : ContDiffAt ℝ (n+1:ℕ) (fun y => ∑ j : Fin n, F j t y) 0 :=
      ContDiffAt.sum (fun j _ => hFin j)
    rw [hFunc,iteratedDeriv_fun_sub (hLog.add hs) contDiffAt_const, iteratedDeriv_const,
      iteratedDeriv_fun_add hLog hs, iteratedDeriv_fun_sum (fun j _ => hFin j)]
    simp
  have hc (j : Fin n) :
      ContinuousAt (fun t => iteratedDeriv (n+1) (F j t) 0) 0 := by
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
      simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
    have hd : ContinuousAt (fun t => analyticCandidate n (moments μ A) (-t) j) 0 := by
      have h1 : Tendsto (fun s => analyticCandidate n (moments μ A) s j) (𝓝 (0:ℝ))
          (𝓝 (analyticCandidate n (moments μ A) 0 j)) :=
        (corrector_analytic n _ hm j).continuousAt.tendsto
      simpa only [ContinuousAt, neg_zero, Function.comp_def] using h1.comp hneg
    simp only [hD]
    exact hd.neg.mul ((continuousAt_const.mul (ratio_derivative_continuous_at_t j.val n).continuousAt).sub
      continuousAt_const)
  have h : ContinuousAt (fun t => iteratedDeriv (n+1) (ExcursionPhysicalCorrector.R μ A n t) 0) 0 := by
    simp only [hDer]
    have hsum (s : Finset (Fin n)) :
        ContinuousAt (fun t => ∑ j ∈ s, iteratedDeriv (n+1) (F j t) 0) 0 := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (continuousAt_const (x := (0:ℝ)) (y := (0:ℝ)))
      | @insert i s hi ih => simpa only [Finset.sum_insert hi, ← Pi.add_def] using (hc i).add ih
    simpa only [← Pi.add_def] using (continuousAt_const (y :=
      iteratedDeriv (n+1) (fun y : ℝ => Real.log (1+y)) 0)).add (hsum Finset.univ)
  exact h.div_const _


theorem actual_near_tail_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (n : ℕ) (hA : ∀ j : Fin n, Integrable (fun ω => (A ω)^(j.val+1)) μ)
    (hm : ∀ i : Fin n, moments μ A i.val ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝 0,
      ∀ y ∈ Icc (0:ℝ) 1, |ExcursionPhysicalCorrector.R μ A n t y| ≤ C*y^(n+1) := by
  let c := fun t : ℝ => jet (ExcursionPhysicalCorrector.R μ A n t) (n+1)
  have hc : ContinuousAt c 0 := actual_integer_coefficient_continuous μ A n hA hm
  have hab : ContinuousAt (fun t => |c t|) 0 := continuous_abs.continuousAt.comp hc
  let D := |c 0|+1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), |c t| ≤ D :=
    (hab.tendsto.eventually (gt_mem_nhds (show |c 0| < D by dsimp [D]; linarith))).mono
      (fun _ h => h.le)
  obtain ⟨C,hC,h⟩ := actual_integer_remainder μ A n hA hm
  refine ⟨D+C, add_nonneg hD hC,?_⟩
  filter_upwards [h,hd] with t ht hdt y hy
  have htri := abs_sub_le (ExcursionPhysicalCorrector.R μ A n t y) (c t * y^(n+1)) 0
  rw [sub_zero, sub_zero, abs_mul, abs_of_nonneg (pow_nonneg hy.1 _)] at htri
  calc
    _ ≤ _ := htri
    _ ≤ C*y^(n+2)+D*y^(n+1) := add_le_add (ht y hy)
      (mul_le_mul_of_nonneg_right hdt (pow_nonneg hy.1 _))
    _ ≤ (D+C)*y^(n+1) := by
      rw [show n+2=(n+1)+1 by omega, pow_succ, ← mul_assoc, add_mul]
      have hh := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (pow_nonneg hy.1 (n+1)) hy.2) hC
      linarith

end ExcursionUniformRemainder
