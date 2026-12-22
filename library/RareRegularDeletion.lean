module

public import RareCriticalStationaryBlock
public import RareAffineSecondMoment

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace RareRegularDeletion

def centered (g d : ℝ → ℂ) (b s t : ℝ) : ℂ :=
  g (b+s)-g (b+t)-(s-t) • d b

private theorem mvt {f d : ℝ → ℂ} {ell C s t : ℝ}
    (hs : ell≤s) (ht : ell≤t)
    (hd : ∀ x≥ell, HasDerivAt f (d x) x) (hb : ∀ x≥ell, ‖d x‖≤C) :
    ‖f s-f t‖≤C*|s-t| := by
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ici ell)
      (f := f) (f' := d) (fun x hx => (hd x hx).hasDerivWithinAt)
      (fun x hx => hb x hx) (convex_Ici ell) ht hs)

private theorem centered_bound_aux {g d e : ℝ → ℂ} {ell C b s t : ℝ}
    (hC : 0≤C) (h0 : ell≤b) (hs : ell≤b+s) (ht : ell≤b+t)
    (hd : ∀ x≥ell, HasDerivAt g (d x) x) (he : ∀ x≥ell, HasDerivAt d (e x) x)
    (hb : ∀ x≥ell, ‖e x‖≤C) :
    ‖centered g d b s t‖ ≤ (C*(|s| +|t|))*|s-t| := by
  let F (x : ℝ) := g (b+x)-x • d b
  let F' (x : ℝ) := d (b+x)-d b
  have hfd (x : ℝ) (hx : x ∈ uIcc s t) : HasDerivAt F (F' x) x := by
    have hfloor : ell≤b+x := by
      have hh : min s t ≤ x := hx.1
      rcases le_total s t with h | h
      · rw [min_eq_left h] at hh; linarith
      · rw [min_eq_right h] at hh; linarith
    have hd' := (hd (b+x) hfloor).scomp x ((hasDerivAt_id' x).const_add b)
    change HasDerivAt ((g ∘ fun x => b+x) - fun x => x • d b) (F' x) x
    simpa only [F',one_smul] using (hd'.sub ((hasDerivAt_id' x).smul_const (d b)))
  have hfdBound (x : ℝ) (hx : x ∈ uIcc s t) : ‖F' x‖≤C*(|s| +|t|) := by
    have hfloor : ell≤b+x := by
      have hh : min s t ≤ x := hx.1
      rcases le_total s t with h | h
      · rw [min_eq_left h] at hh; linarith
      · rw [min_eq_right h] at hh; linarith
    have hxB : |x|≤|s| +|t| := by
      apply abs_le.mpr
      constructor
      · have h₁ := (neg_abs_le s); have h₂ := (neg_abs_le t)
        exact (le_min (by linarith [abs_nonneg t]) (by linarith [abs_nonneg s])).trans hx.1
      · have h₁ := le_abs_self s; have h₂ := le_abs_self t
        exact hx.2.trans (max_le (by linarith [abs_nonneg t]) (by linarith [abs_nonneg s]))
    have h := mvt hfloor h0 he hb
    rw [show b+x-b=x by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left hxB hC)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc s t)
    (f := F) (f' := F') (fun x hx => (hfd x hx).hasDerivWithinAt)
    hfdBound (convex_uIcc _ _) right_mem_uIcc left_mem_uIcc
  have heq : F s-F t=centered g d b s t := by unfold F centered; rw [sub_smul]; abel
  rw [heq,Real.norm_eq_abs] at hh
  exact hh

theorem centered_bound {g d e : ℝ → ℂ} {ell C b s t : ℝ}
    (hC : 0≤C) (h0 : ell≤b) (hs : ell≤b+s) (ht : ell≤b+t)
    (hd : ∀ x≥ell, HasDerivAt g (d x) x) (he : ∀ x≥ell, HasDerivAt d (e x) x)
    (hb : ∀ x≥ell, ‖e x‖≤C) :
    ‖centered g d b s t‖ ≤ (C*(|s| +|t|))*|s-t| := centered_bound_aux hC h0 hs ht hd he hb

theorem shift_bound {g d e f : ℝ → ℂ} {ell C b s t : ℝ}
    (hC : 0≤C) (h0 : ell≤b) (hs : ell≤b+s) (ht : ell≤b+t)
    (h0' : ell≤0) (hs' : ell≤s) (ht' : ell≤t)
    (hd : ∀ x≥ell, HasDerivAt g (d x) x) (he : ∀ x≥ell, HasDerivAt d (e x) x)
    (hf : ∀ x≥ell, HasDerivAt e (f x) x)
    (hb : ∀ x≥ell, ‖e x‖≤C) (hb' : ∀ x≥ell, ‖f x‖≤C) :
    ‖centered g d b s t-centered g d 0 s t‖ ≤
      (2*C*min 1 |b|)*(|s| +|t|)*|s-t| := by
  let ell' := max ell (ell-b)
  have d0 : ell' ≤ 0 := max_le h0' (by linarith)
  have ds : ell' ≤ s := max_le hs' (by linarith)
  have dt : ell' ≤ t := max_le ht' (by linarith)
  let G (x : ℝ) := g (b+x)-g x
  let D (x : ℝ) := d (b+x)-d x
  let E (x : ℝ) := e (b+x)-e x
  have floor (x : ℝ) (hx : ell'≤x) : ell≤b+x ∧ ell≤x := by
    have hm := le_max_right ell (ell-b)
    exact ⟨by linarith,(le_max_left ..).trans hx⟩
  have hGD (x : ℝ) (hx : ell'≤x) : HasDerivAt G (D x) x := by
    change HasDerivAt ((g ∘ fun x => b+x)-g) (D x) x
    simpa only [D,one_smul] using
      (((hd _ (floor _ hx).1).scomp x ((hasDerivAt_id' x).const_add b)).sub (hd x (floor _ hx).2))
  have hDE (x : ℝ) (hx : ell'≤x) : HasDerivAt D (E x) x := by
    change HasDerivAt ((d ∘ fun x => b+x)-d) (E x) x
    simpa only [E,one_smul] using
      (((he _ (floor _ hx).1).scomp x ((hasDerivAt_id' x).const_add b)).sub (he x (floor _ hx).2))
  have hE (x : ℝ) (hx : ell'≤x) : ‖E x‖≤2*C*min 1 |b| := by
    by_cases hh : |b|≤1
    · rw [min_eq_right hh]
      have he' := mvt (floor _ hx).1 (floor _ hx).2 hf hb'
      rw [show b+x-x=b by ring] at he'
      exact he'.trans (by nlinarith [mul_nonneg hC (abs_nonneg b)])
    · rw [min_eq_left (lt_of_not_ge hh).le,mul_one]
      exact (norm_sub_le _ _).trans (by linarith [hb (b+x) (floor _ hx).1,hb x (floor _ hx).2])
  have H := centered_bound_aux (show 0≤2*C*min 1 |b| by positivity) d0
    (by simpa using ds) (by simpa using dt) hGD hDE hE
  have heq : centered G D 0 s t = centered g d b s t-centered g d 0 s t := by
    unfold centered G D
    simp only [zero_add,smul_sub]
    abel
  rw [heq] at H
  exact H

end RareRegularDeletion


namespace RareRegularDeletion

private theorem interval_mvt {f d : ℝ → ℂ} {C x : ℝ}
    (hd : ∀ y ∈ uIcc 0 x, HasDerivAt f (d y) y)
    (hb : ∀ y ∈ uIcc 0 x, ‖d y‖≤C) : ‖f x-f 0‖≤C*|x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc 0 x)
    (f := f) (f' := d) (fun y hy => (hd y hy).hasDerivWithinAt) hb
    (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  simpa only [sub_zero,Real.norm_eq_abs] using h

private theorem abs_uIcc {x y : ℝ} (hy : y ∈ uIcc 0 x) : |y| ≤ |x| := by
  rcases le_total 0 x with hn | hn
  · rw [uIcc_of_le hn] at hy
    rw [abs_of_nonneg hy.1,abs_of_nonneg hn]; exact hy.2
  · rw [uIcc_of_ge hn] at hy
    rw [abs_of_nonpos hy.2,abs_of_nonpos hn]; exact neg_le_neg hy.1

private theorem uIcc_trans {x y z : ℝ} (hy : y ∈ uIcc 0 x) (hz : z ∈ uIcc 0 y) :
    z ∈ uIcc 0 x := by
  rcases le_total 0 x with hx | hx
  · rw [uIcc_of_le hx] at hy ⊢
    rw [uIcc_of_le hy.1] at hz
    exact ⟨hz.1,hz.2.trans hy.2⟩
  · rw [uIcc_of_ge hx] at hy ⊢
    rw [uIcc_of_ge hy.2] at hz
    exact ⟨hy.1.trans hz.1,hz.2⟩

theorem signed_quadratic_error {g d e f : ℝ → ℂ} {C x ell : ℝ}
    (hC : 0≤C) (h0 : g 0=0) (h1 : d 0=0) (hell : ell≤0) (hx : ell≤x)
    (hd : ∀ z≥ell, HasDerivAt g (d z) z)
    (he : ∀ z≥ell, HasDerivAt d (e z) z)
    (hf : ∀ z≥ell, HasDerivAt e (f z) z) (hb : ∀ z≥ell, ‖f z‖≤C) :
    ‖g x-(x^2/2) • e 0‖≤C*|x| ^3 := by
  let G (y : ℝ) := g y-(y^2/2) • e 0
  let D (y : ℝ) := d y-y • e 0
  have hfloor (y : ℝ) (hy : y ∈ uIcc 0 x) : ell≤y := (le_min hell hx).trans hy.1
  have hGD (y : ℝ) (hy : y ∈ uIcc 0 x) : HasDerivAt G (D y) y := by
    change HasDerivAt (g - fun t : ℝ => (t^2/2) • e 0) (D y) y
    have h := (((hasDerivAt_id' y).pow 2).div_const 2).smul_const (e 0)
    simpa only [D,id_eq,Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat,mul_one,pow_one,
      show (2:ℝ)*y/2=y by ring] using ((hd y (hfloor y hy)).sub h)
  have hDE (y : ℝ) (hy : y ∈ uIcc 0 x) : HasDerivAt D (e y-e 0) y := by
    change HasDerivAt (d - fun t : ℝ => t • e 0) (e y-e 0) y
    simpa only [one_smul] using ((he y (hfloor y hy)).sub ((hasDerivAt_id' y).smul_const (e 0)))
  have hD0 : D 0 = 0 := by simp [D,h1]
  have hD (y : ℝ) (hy : y ∈ uIcc 0 x) : ‖D y‖ ≤ C*|x| ^2 := by
    have H := interval_mvt (x := y) (fun z hz => hDE z (uIcc_trans hy hz)) (fun z hz => by
      calc
        _ ≤ C*|z| := interval_mvt (x := z) (fun w hw => hf w (hfloor w (uIcc_trans hy (uIcc_trans hz hw))))
          (fun w hw => hb w (hfloor w (uIcc_trans hy (uIcc_trans hz hw))))
        _ ≤ C*|x| := mul_le_mul_of_nonneg_left (abs_uIcc (uIcc_trans hy hz)) hC)
    rw [hD0,sub_zero] at H
    exact H.trans (by nlinarith [mul_le_mul_of_nonneg_left (abs_uIcc hy) (mul_nonneg hC (abs_nonneg x))])
  have hG0 : G 0 = 0 := by simp [G,h0]
  have H := interval_mvt hGD hD
  rw [hG0,sub_zero] at H
  exact H.trans_eq (by ring)

end RareRegularDeletion



namespace RareRegularDeletion

theorem regular_pointwise {g d e f : ℝ → ℂ} {C ell z G : ℝ}
    (hC : 0≤C) (h0 : g 0=0) (h1 : d 0=0) (hell : ell<0) (hz : 0≤z)
    (hd : ∀ x≥ell, HasDerivAt g (d x) x)
    (he : ∀ x≥ell, HasDerivAt d (e x) x)
    (hf : ∀ x≥ell, HasDerivAt e (f x) x) (hb : ∀ x≥ell, ‖f x‖≤C)
    (T : ℝ → ℝ) (hT : ∀ a, 0≤T a ∧ T a≤G)
    (hlim : Tendsto T (𝓝[>] (0:ℝ)) (𝓝 G)) :
    Tendsto (fun a : ℝ => (a^2)⁻¹ • centered g d 0 (a*(z*T a+(z-1))) (a*z*T a))
      (𝓝[>] (0:ℝ)) (𝓝 ((z*G*(z-1)+(z-1)^2/2) • e 0)) := by
  let s (a : ℝ) := z*T a+(z-1)
  let t (a : ℝ) := z*T a
  let δ := z-1
  let F (a : ℝ) := (a^2)⁻¹ • centered g d 0 (a*s a) (a*t a)
  let G0 (a : ℝ) := (z*T a*δ+δ^2/2) • e 0
  have hf' : Tendsto G0 (𝓝[>] (0:ℝ)) (𝓝 ((z*G*δ+δ^2/2) • e 0)) :=
    ((((hlim.const_mul z).mul_const δ).add_const (δ^2/2)).smul_const (e 0))
  have hErr : Tendsto (fun a => ‖F a-G0 a‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    let M := z*G+|δ|
    have hG := (hT 0).1.trans (hT 0).2
    have hM : 0≤M := by dsimp [M]; positivity
    refine squeeze_zero' (g := fun a => (2*C*M^3)*a)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : (0:ℝ)< -ell))] with a ha ha'
      have ha0 : 0<a := ha
      have ha1 : a< -ell := ha'
      have ht0 : 0≤t a := mul_nonneg hz (hT a).1
      have hsE : ell≤a*s a := by
        have h := mul_nonneg ha0.le (add_nonneg ht0 hz)
        dsimp only [s,t] at *
        nlinarith
      have htE : ell≤a*t a := hell.le.trans (mul_nonneg ha0.le ht0)
      have htB : |t a| ≤ M := by
        rw [abs_of_nonneg ht0]
        exact (mul_le_mul_of_nonneg_left (hT a).2 hz).trans (le_add_of_nonneg_right (abs_nonneg δ))
      have hsB : |s a| ≤ M := by
        refine (abs_add_le ..).trans (add_le_add_left ?_ |δ|)
        rw [abs_of_nonneg ht0]
        exact mul_le_mul_of_nonneg_left (hT a).2 hz
      have heq : F a-G0 a =
          (a^2)⁻¹ • ((g (a*s a)-((a*s a)^2/2) • e 0)-(g (a*t a)-((a*t a)^2/2) • e 0)) := by
        dsimp only [F,G0,centered]
        rw [zero_add,zero_add,h1,smul_zero,sub_zero]
        have hc : z*T a*δ+δ^2/2 =
            (a^2)⁻¹*((a*s a)^2/2-(a*t a)^2/2) := by
          dsimp only [δ,s,t]
          field_simp; ring
        rw [hc,←smul_smul,sub_smul,←smul_sub]
        congr 1
        abel
      rw [heq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg a))]
      calc
        _ ≤ (a^2)⁻¹*(C*|a*s a| ^3+C*|a*t a| ^3) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg a))
          exact (norm_sub_le _ _).trans (add_le_add
            (signed_quadratic_error hC h0 h1 hell.le hsE hd he hf hb)
            (signed_quadratic_error hC h0 h1 hell.le htE hd he hf hb))
        _ ≤ (a^2)⁻¹*(C*(a*M)^3+C*(a*M)^3) := by
          rw [abs_mul,abs_mul,abs_of_nonneg ha0.le]
          exact mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsB ha0.le) _) hC)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left htB ha0.le) _) hC))
            (inv_nonneg.mpr (sq_nonneg a))
        _ = _ := by field_simp; ring
    · have h := (continuous_id.continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa only [mul_zero,id_eq] using h.const_mul (2*C*M^3)
  have hErr' := (tendsto_zero_iff_norm_tendsto_zero).2 hErr
  have H := hErr'.add hf'
  have hh : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 ((z*G*δ+δ^2/2) • e 0)) := by
    simpa only [sub_add_cancel,zero_add] using H
  simpa only [F,s,t,mul_assoc,δ] using hh

end RareRegularDeletion

end
