module

public import RareRawProductStrip

@[expose] public section

open MeasureTheory
namespace RareVisibleModulus
open RareStripHellinger RareHellingerProduct

theorem scalar_ordered (x y z : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hz : -(1/2 : ℝ) ≤ z) :
    sqH (1+x*z) (1+y*z) ≤ 2*(y-x)*sqH 1 (1+z) := by
  unfold sqH
  rw [Real.sqrt_one]
  have hy0 : 0 ≤ y := hx.trans hxy
  have hx1 : x ≤ 1 := hxy.trans hy
  have hd : 0 ≤ y-x := sub_nonneg.mpr hxy
  have hd1 : y-x ≤ 1 := by linarith
  by_cases hzp : 0 ≤ z
  · let a := Real.sqrt (1+x*z)
    let b := Real.sqrt (1+y*z)
    let c := Real.sqrt (1+(y-x)*z)
    let e := Real.sqrt (1+z)
    change (a-b)^2 ≤ 2*(y-x)*(1-e)^2
    have ha : 1 ≤ a := by dsimp [a]; exact Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hx hzp])
    have hab : a ≤ b := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hd hzp])
    have hc : 1 ≤ c := by dsimp [c]; exact Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hd hzp])
    have hce : c ≤ e := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hd1) hzp])
    have hcb : c ≤ b := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hx hzp])
    have ha2 : a^2 = 1+x*z := Real.sq_sqrt (by positivity)
    have hb2 : b^2 = 1+y*z := Real.sq_sqrt (by positivity)
    have hc2 : c^2 = 1+(y-x)*z := Real.sq_sqrt (by positivity)
    have he2 : e^2 = 1+z := Real.sq_sqrt (by positivity)
    have hdiff : b-a ≤ c-1 := by
      have hh := mul_le_mul_of_nonneg_left (show c+1 ≤ b+a by linarith) (sub_nonneg.mpr hab)
      have hh' : (b-a)*(c+1) ≤ (c-1)*(c+1) := by nlinarith
      exact le_of_mul_le_mul_right hh' (by linarith)
    have hr : (c-1)/(c+1) ≤ (e-1)/(e+1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hcId : (c-1)^2 = ((y-x)*z)*((c-1)/(c+1)) := by
      rw [← mul_div_assoc, eq_div_iff (by linarith : c+1 ≠ 0)]
      calc
        _ = (c-1)*(c^2-1) := by ring
        _ = _ := by rw [hc2]; ring
    have heId : (1-e)^2 = z*((e-1)/(e+1)) := by
      rw [← mul_div_assoc, eq_div_iff (by linarith : e+1 ≠ 0)]
      calc
        _ = (e-1)*(e^2-1) := by ring
        _ = _ := by rw [he2]; ring
    have hcs : (c-1)^2 ≤ (y-x)*(1-e)^2 := by
      rw [hcId, heId, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hr (mul_nonneg hd hzp)
    nlinarith [mul_nonneg (show 0 ≤ c-1-(b-a) by linarith) (show 0 ≤ c-1+(b-a) by linarith),
      mul_nonneg hd (sq_nonneg (1-e))]
  · let a := Real.sqrt (1+x*z)
    let b := Real.sqrt (1+y*z)
    let e := Real.sqrt (1+z)
    change (a-b)^2 ≤ 2*(y-x)*(1-e)^2
    have hzn : z ≤ 0 := le_of_not_ge hzp
    have hxa : (1/2 : ℝ) ≤ 1+x*z := by nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (neg_nonneg.mpr hzn)]
    have hyb : (1/2 : ℝ) ≤ 1+y*z := by nlinarith [mul_nonneg (sub_nonneg.mpr hy) (neg_nonneg.mpr hzn)]
    have ha2 : a^2 = 1+x*z := Real.sq_sqrt (by linarith)
    have hb2 : b^2 = 1+y*z := Real.sq_sqrt (by linarith)
    have he2 : e^2 = 1+z := Real.sq_sqrt (by linarith)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have he : 0 ≤ e := Real.sqrt_nonneg _
    have he1 : e ≤ 1 := by calc
      e ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
    have haa : Real.sqrt (1/2) ≤ a := Real.sqrt_le_sqrt hxa
    have hbb : Real.sqrt (1/2) ≤ b := Real.sqrt_le_sqrt hyb
    have hs := Real.sq_sqrt (by norm_num : 0 ≤ (1/2 : ℝ))
    have hden : 2 ≤ (a+b)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ a+b-2*Real.sqrt (1/2) by linarith)
        (show 0 ≤ a+b+2*Real.sqrt (1/2) by positivity)]
    have hnum : (a-b)*(a+b) = -(y-x)*z := by nlinarith
    have hnum2 : (a-b)^2*(a+b)^2 = (y-x)^2*z^2 := by
      calc
        _ = ((a-b)*(a+b))^2 := by ring
        _ = _ := by rw [hnum]; ring
    have hle : 2*(a-b)^2 ≤ (y-x)^2*z^2 := by
      rw [← hnum2, mul_comm 2]
      exact mul_le_mul_of_nonneg_left hden (sq_nonneg _)
    have hze : z = (e-1)*(e+1) := by nlinarith
    have hze2 : z^2 ≤ 4*(1-e)^2 := by
      rw [hze, mul_pow, show (e-1)^2 = (1-e)^2 by ring, ← mul_comm ((1-e)^2)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    have hgap : (y-x)^2 ≤ y-x := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd1)]
    calc
      (a-b)^2 ≤ ((y-x)^2*z^2)/2 := by linarith
      _ ≤ ((y-x)*(4*(1-e)^2))/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul hgap hze2 (sq_nonneg _) hd
      _ = _ := by ring

theorem scalar (x y z : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : -(1/2 : ℝ) ≤ z) :
    sqH (1+x*z) (1+y*z) ≤ 2*|y-x| *sqH 1 (1+z) := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact scalar_ordered x y z hx h hy1 hz
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    convert scalar_ordered y x z hy h hx1 hz using 1
    unfold sqH
    ring

theorem affine_nonneg {x z : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (hz : -(1/2 : ℝ) ≤ z) : 0 ≤ 1+x*z := by
  nlinarith [mul_nonneg h0 (show 0 ≤ z+1/2 by linarith)]

theorem cost_affine {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (z : Ω → ℝ) (hi : Integrable z μ)
    (hz : ∀ ω, -(1/2 : ℝ) ≤ z ω)
    {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    cost μ (fun ω => 1+x*z ω) (fun ω => 1+y*z ω) ≤
      2*|y-x| *cost μ (fun _ => 1) (fun ω => 1+z ω) := by
  have h (t : ℝ) : Integrable (fun ω => 1+t*z ω) μ :=
    (integrable_const 1).add (hi.const_mul t)
  have h₁ := (cost_affinity μ _ _ (h x) (h y)
    (fun ω => affine_nonneg hx hx1 (hz ω)) (fun ω => affine_nonneg hy hy1 (hz ω))).1
  have h₂ := (cost_affinity μ _ _ (integrable_const 1)
    ((integrable_const 1).add hi) (fun _ => zero_le_one) (fun ω => by change 0 ≤ 1+z ω; linarith [hz ω])).1
  unfold cost
  rw [← integral_const_mul]
  exact integral_mono h₁ (h₂.const_mul _) (fun ω => scalar x y (z ω) hx hx1 hy hy1 (hz ω))

theorem one_sub_pow_le (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    1-a^n ≤ n*(1-a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := n) ha ha1) (sub_nonneg.mpr ha1)
    linarith

theorem affinity_endpoint_budget (a b : ℝ) (n : ℕ)
    (ha : 0 < a) (hb : 0 < b) (h : b ≤ a^n) :
    n*(1-a) ≤ -Real.log b := by
  have h₁ := Real.log_le_sub_one_of_pos ha
  have h₂ := Real.log_le_log hb h
  rw [Real.log_pow] at h₂
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ a-1-Real.log a by linarith)]

theorem product_cost_bound (a b c d : ℝ) (n : ℕ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 < b) (hc : 0 < c)
    (hcb : c ≤ b^n) (hscalar : 1-a ≤ 2*d*(1-b)) (hd : 0 ≤ d) :
    2*(1-a^n) ≤ -4*Real.log c*d := by
  have h₁ := one_sub_pow_le a ha ha1 n
  have h₂ := affinity_endpoint_budget b c n hb hc hcb
  have h₃ := mul_le_mul_of_nonneg_left hscalar (Nat.cast_nonneg (α := ℝ) n)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*d by positivity)
  nlinarith

open RareRawProductStrip in
/-- Exact independent product of the visible affine block densities. Parameter
coordinates are scaled onto [0,1]; z is the increment at the maximum parameter. -/
theorem visible_product_cost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (z : Ω → ℝ) (hi : Integrable z μ)
    (hz : ∀ ω, -(1/2 : ℝ) ≤ z ω) (hzero : ∫ ω, z ω ∂μ = 0)
    (n : ℕ) {x y c : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hc : 0 < c)
    (hcap : c ≤ affinity (Measure.pi (fun _ : Fin n => μ))
      (joint (fun _ _ => 1)) (joint (fun _ ω => 1+z ω))) :
    cost (Measure.pi (fun _ : Fin n => μ))
      (joint (fun _ ω => 1+x*z ω)) (joint (fun _ ω => 1+y*z ω)) ≤
      -4*Real.log c*|y-x| := by
  let f (t : ℝ) (ω : Ω) : ℝ := 1+t*z ω
  have hf (t : ℝ) : Integrable (f t) μ := (integrable_const 1).add (hi.const_mul t)
  have hn (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (ω : Ω) : 0 ≤ f t ω :=
    affine_nonneg h0 h1 (hz ω)
  have hm (t : ℝ) : ∫ ω, f t ω ∂μ = 1 := by
    unfold f
    rw [integral_add (integrable_const 1) (hi.const_mul t), integral_const_mul, hzero]
    simp
  let P (t : ℝ) := joint (fun _ : Fin n => f t)
  have hp₀ : P 0 = joint (fun _ : Fin n => fun _ : Ω => (1 : ℝ)) := by
    funext w
    simp [P,joint,f]
  have hp₁ : P 1 = joint (fun _ : Fin n => fun ω => 1+z ω) := by
    funext w
    simp [P,joint,f]
  have ah (r s : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
      affinity (Measure.pi (fun _ : Fin n => μ)) (P r) (P s) =
        (affinity μ (f r) (f s))^n := by
    rw [affinity_joint _ _ _ (fun _ => hn r hr hr1) (fun _ => hn s hs hs1)]
    simp
  have c1 (r s : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
      cost μ (f r) (f s) = 2*(1-affinity μ (f r) (f s)) := by
    rw [(cost_affinity μ _ _ (hf r) (hf s) (hn r hr hr1) (hn s hs hs1)).2, hm, hm]
    ring
  have cc := cost_affine μ z hi hz hx hx1 hy hy1
  change cost μ (f x) (f y) ≤ 2*|y-x| * cost μ (fun _ => 1) (fun ω => 1+z ω) at cc
  have he0 : f 0 = fun _ => 1 := by funext w; simp [f]
  have he1 : f 1 = fun ω => 1+z ω := by funext w; simp [f]
  rw [← he0, ← he1, c1 x y hx hx1 hy hy1, c1 0 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)] at cc
  have a0 : 0 ≤ affinity μ (f x) (f y) :=
    integral_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have a1 : affinity μ (f x) (f y) ≤ 1 :=
    by linarith [cost_nonneg μ (f x) (f y), c1 x y hx hx1 hy hy1]
  rw [← hp₀, ← hp₁, ah 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at hcap
  have b0 : 0 < affinity μ (f 0) (f 1) := by
    have hf0 (ω : Ω) : (1/2 : ℝ) ≤ f 1 ω := by simpa [f] using (show (1/2 : ℝ) ≤ 1+z ω by linarith [hz ω])
    have hh := integral_mono (integrable_const (μ := μ) (Real.sqrt (1/2)))
      (affinity_integrable μ (f 0) (f 1) (hf 0) (hf 1) (hn 0 (by norm_num) (by norm_num))
        (hn 1 (by norm_num) (by norm_num))) (fun ω => by
          rw [he0]
          simpa using Real.sqrt_le_sqrt (hf0 ω))
    have hpos : 0 < Real.sqrt (1/2 : ℝ) := by positivity
    have hhl : Real.sqrt (1/2 : ℝ) ≤ affinity μ (f 0) (f 1) := by simpa [affinity] using hh
    exact hpos.trans_le hhl
  change cost (Measure.pi (fun _ : Fin n => μ)) (P x) (P y) ≤ _
  rw [(cost_affinity _ _ _ (joint_integrable _ _ (fun _ => hf x))
    (joint_integrable _ _ (fun _ => hf y)) (joint_nonneg _ (fun _ => hn x hx hx1))
    (joint_nonneg _ (fun _ => hn y hy hy1))).2, joint_unit _ _ (fun _ => hm x),
    joint_unit _ _ (fun _ => hm y), ah x y hx hx1 hy hy1]
  have htotal := product_cost_bound _ _ _ _ n a0 a1 b0 hc hcap
    (by linarith only [cc]) (abs_nonneg (y-x))
  linarith only [htotal]

end RareVisibleModulus
