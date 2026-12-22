module

public import ExcursionAllRoots
public import ExcursionHavretLiteralCounterexample

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Classical Matrix.Norms.Operator
namespace ExcursionHavretNotation
open ExcursionAllRoots
noncomputable section

def J {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → ℝ) (α : ℝ) : ℝ :=
  (∫ x, increment Z α x ∂P)^2 / (α * ∫ x, logTilt Z α x ∂P)
def C_Z {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → ℝ) (α : ℝ) : ℝ :=
  if integerRoot α then 2 * J P Z α else Real.pi * J P Z α / |Real.sin (Real.pi*α)|
def L {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → ℝ) (ε : ℝ) : ℝ := ExcursionPhysicalLambda.stationaryRate P Z (ε^2)
def regular {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → ℝ) (α ε : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (degree α),
    (-1:ℝ)^(j+2) *
      ExcursionActualRational.regularExpr (degree α) (j+1)
        (ExcursionTaylorBridge.moments P (Z 0)) * ε^(2*(j+1))
def singularScale (α ε : ℝ) : ℝ :=
  if integerRoot α then ε^(2*α)*Real.log ε⁻¹ else ε^(2*α)

theorem sin_sign_abs {α : ℝ} (hp : 0<α) (hn : ¬integerRoot α) :
    Real.sin (Real.pi*α) = (-1:ℝ)^(degree α) * |Real.sin (Real.pi*α)| := by
  obtain ⟨lo,hi⟩ := classified_noninteger hp hn
  let n := degree α
  let x : ℝ := Real.pi*(α-(n:ℝ))
  have h₁ : 0<x := mul_pos Real.pi_pos (sub_pos.mpr lo)
  have h₂ : x < Real.pi := by
    have h3 : α-(n:ℝ) < 1 := by dsimp [n]; linarith
    dsimp [x]
    simpa only [mul_one] using mul_lt_mul_of_pos_left h3 Real.pi_pos
  have hpos := Real.sin_pos_of_pos_of_lt_pi h₁ h₂
  have e : Real.pi*α = x+(n:ℝ)*Real.pi := by dsimp [x]; ring
  rw [e,Real.sin_add_nat_mul_pi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos hpos]

theorem scale_sq_right (α ε : ℝ) (hε : 0<ε) :
    scale α (ε^2) = (if integerRoot α then 2 else 1) * singularScale α ε := by
  have hpow : (ε^2)^α = ε^(2*α) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hε.le]
  by_cases h : integerRoot α
  · simp only [scale,singularScale,ite_eq_left h, hpow,← inv_pow,Real.log_pow,Nat.cast_ofNat]
    ring
  · simp [scale,singularScale,h,hpow]

theorem degree_add_two {α : ℝ} (hα : 0<α) :
    degree α+2 = ⌈α⌉₊+1 := by
  have h := Nat.ceil_pos.mpr hα
  unfold degree
  omega

theorem degree_floor {α : ℝ} (hα : 0<α) (hi : ¬ integerRoot α) :
    degree α = ⌊α⌋₊ := by
  obtain ⟨lo,up⟩ := classified_noninteger hα hi
  exact ((Nat.floor_eq_iff hα.le).2 ⟨lo.le,up⟩).symm

theorem coefficient_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → ℝ) {α : ℝ} (hα : 0<α) (hL : Integrable (logTilt Z α) P) :
    coefficient P Z α * (if integerRoot α then 2 else 1) =
      (-1:ℝ)^(⌈α⌉₊+1) * C_Z P Z α := by
  rw [← degree_add_two hα,pow_add]
  norm_num
  by_cases hi : integerRoot α
  · simp only [coefficient,ite_eq_left hL,ite_eq_left hi,prefactor,C_Z,J]
    ring
  · have hs := sin_sign_abs hα hi
    have hh := (prefactor_ne_zero hα)
    rw [prefactor,ite_eq_right hi] at hh
    have hs0 : Real.sin (Real.pi*α) ≠ 0 := fun h => hh (by rw [h,div_zero])
    have hsa : |Real.sin (Real.pi*α)| ≠ 0 := abs_ne_zero.mpr hs0
    have hq : (-1:ℝ)^degree α * (-1:ℝ)^degree α = 1 := by
      rw [← mul_pow]; simp
    simp only [coefficient,ite_eq_left hL,ite_eq_right hi,prefactor,C_Z,J]
    have hr (s a : ℝ) (ha : a ≠ 0) (hs : s ≠ 0) (hh : s*s = 1) :
        Real.pi / (s*a) = s * (Real.pi/a) := by
      apply (div_eq_iff (mul_ne_zero hs ha)).2
      symm
      calc
        _ = (s*s)*(Real.pi/a*a) := by ring
        _ = Real.pi := by rw [hh,div_mul_cancel₀ _ ha,one_mul]
    conv_lhs => rw [hs,hr _ _ hsa (pow_ne_zero _ (by norm_num)) hq]
    ring

/-- Havret's (1.1), with its displayed entries, for the exact matrix used
in the operator-norm limit. -/
theorem transfer_havret (ε z : ℝ) :
    ExcursionMatrixPath.transfer ε z = !![1, ε; ε*z, z] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

open ExcursionPhysicalCorrector ExcursionTaylorBridge in
/-- Corollary 2(a) in Havret's positive coupling notation, with an actual
operator-product rate, explicit positive rational regular coefficients, a
positive singular constant, and the normalized form of the little-o error. -/
theorem finite_tilt_havret_conjecture_1_2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hz : ∀ i x, 0 ≤ Z i x)
    (hi : iIndepFun Z P) (hd : ∀ i, Measure.map (Z i) P = Measure.map (Z 0) P)
    (hnot : ¬ (Z 0 =ᵐ[P] fun _ => (1 : ℝ))) {α : ℝ} (hα : 0<α)
    (hki : Integrable (fun x => (Z 0 x)^α) P)
    (hroot : (∫ x, (Z 0 x)^α ∂P) = 1)
    (hna : ∀ c : ℝ, 0 < c →
      ¬ (∀ᵐ x ∂P, 0 < Z 0 x → Real.log (Z 0 x) ∈ AddSubgroup.zmultiples c))
    (hlog : Integrable (logTilt Z α) P) :
    (∀ ε ∈ Ioc (0:ℝ) 1, ∀ᵐ x ∂P,
      Tendsto (fun m => ExcursionTerminalCorrection.growth ε (fun i => Z i x) m)
        atTop (𝓝 (L P Z ε))) ∧
    (∀ j < degree α,
      let ell := ExcursionActualRational.regularExpr (degree α) (j+1)
      ExcursionActualRational.RationalPrefix (j+1) ell ∧ 0 < ell (moments P (Z 0))) ∧
    0 < C_Z P Z α ∧
    Tendsto (fun ε => (L P Z ε - regular P Z α ε) / singularScale α ε)
      (𝓝[>] 0) (𝓝 ((-1:ℝ)^(⌈α⌉₊+1)*C_Z P Z α)) := by
  obtain ⟨hG,hT,_,hD,hLH,_,hR⟩ :=
    actual_all_positive_roots P Z hZ hz hi hd hnot hα hki hroot hna
  have hj : 0 < J P Z α := div_pos (sq_pos_of_pos hD.2) (mul_pos hα (hLH hlog))
  have hc : 0 < C_Z P Z α := by
    by_cases h : integerRoot α
    · simp only [C_Z,ite_eq_left h]; positivity
    · have hs := prefactor_ne_zero hα
      rw [prefactor,ite_eq_right h] at hs
      have hs0 : Real.sin (Real.pi*α) ≠ 0 := fun hp => hs (by rw [hp,div_zero])
      simp only [C_Z,ite_eq_right h]
      exact div_pos (mul_pos Real.pi_pos hj) (abs_pos.mpr hs0)
  have hp (ε : ℝ) : polynomial P Z α (ε^2) = regular P Z α ε := by
    unfold polynomial regular
    apply Finset.sum_congr rfl
    intro r hr
    rw [(hR r (Finset.mem_range.mp hr)).2.2,pow_mul]
  refine ⟨?_,fun j hj => ⟨(hR j hj).1,(hR j hj).2.1⟩,hc,?_⟩
  · intro ε hε
    have hs : ε^2 ∈ Ioc (0:ℝ) 1 := ⟨pow_pos hε.1 _,pow_le_one₀ hε.1.le hε.2⟩
    simpa only [Real.sqrt_sq hε.1.le,L] using hG (ε^2) hs
  · have H := (hT.comp ExcursionHavret.tendsto_sq_right_zero).mul
      (tendsto_const_nhds (x := if integerRoot α then (2:ℝ) else 1))
    rw [coefficient_sq P Z hα hlog] at H
    refine H.congr' ?_
    filter_upwards [(show ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e from self_mem_nhdsWithin)] with e he
    simp only [Function.comp_apply,L,hp,scale_sq_right α e he]
    by_cases h : integerRoot α <;> simp only [h,ite_true,ite_false,one_mul,mul_one]
    rw [mul_comm (2:ℝ),div_mul_eq_div_div,div_mul_cancel₀ _ (by norm_num)]

end
end ExcursionHavretNotation
