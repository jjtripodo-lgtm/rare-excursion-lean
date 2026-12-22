module

public import RareL2Series
public import RareL2Char
public import RareExponentialLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators
namespace RareCommonLikelihood
open RareL2Series RareL2Char RareExponentialLimit

def cutoffLog {H : Type*} {S : ℕ → Type*} (X : H → (i : ℕ) → S i → ℝ)
    (d : H → ℕ → ℝ) (h : H) (n : ℕ) (w : (i : ℕ) → S i) : ℝ :=
  (∑ i ∈ Finset.range n, X h i (w i)) + d h n

/-- One common null law for all likelihoods, even on an uncountable parameter
set. Only fixed finite likelihood vectors are required to converge jointly. -/
theorem infinitePi_likelihood_process {H : Type*} {S : ℕ → Type*}
    [∀ i, MeasurableSpace (S i)] (P : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (P i)]
    (X : H → (i : ℕ) → S i → ℝ) (mX : ∀ h i, Measurable (X h i))
    (hX : ∀ h i, MemLp (X h i) 2 (P i))
    (hc : ∀ h i, ∫ w, X h i w ∂(P i) = 0)
    (hS : ∀ h, Summable (fun i => ∫ w, (X h i w)^2 ∂(P i)))
    (d : H → ℕ → ℝ) (c : H → ℝ) (hd : ∀ h, Tendsto (d h) atTop (𝓝 (c h)))
    (i₁ : ∀ h n, Integrable (fun w => Real.exp (cutoffLog X d h n w)) (Measure.infinitePi P))
    (m₁ : ∀ h n, (∫ w, Real.exp (cutoffLog X d h n w) ∂(Measure.infinitePi P)) = 1)
    (moment : ∀ h, ∃ p > (1:ℝ), ∃ B : ℝ,
      (∀ n, Integrable (fun w => Real.exp (p*cutoffLog X d h n w)) (Measure.infinitePi P)) ∧
      ∀ n, (∫ w, Real.exp (p*cutoffLog X d h n w) ∂(Measure.infinitePi P)) ≤ B) :
    let ν := Measure.infinitePi P
    ∃ G : H → ((i : ℕ) → S i) → ℝ,
      (∀ h, Measurable (G h)) ∧
      (∀ h, Integrable (fun w => Real.exp (G h w)) ν) ∧
      (∀ h, (∫ w, Real.exp (G h w) ∂ν) = 1) ∧
      (∀ h, Tendsto (fun n => ∫ w, |Real.exp (cutoffLog X d h n w)-Real.exp (G h w)| ∂ν)
        atTop (𝓝 0)) ∧
      ∀ (k : ℕ) (a : Fin k → H) (t : Grid k),
        Tendsto (fun n => charFun (ν.map (fun w => WithLp.toLp 2
          (fun j => cutoffLog X d (a j) n w))) t) atTop
        (𝓝 (charFun (ν.map (fun w => WithLp.toLp 2 (fun j => G (a j) w))) t)) := by
  classical
  let ν := Measure.infinitePi P
  let y (h : H) (i : ℕ) := (coordWeight_memLp P (X h) (hX h) i).toLp (fun w : (i : ℕ) → S i => X h i (w i))
  let V (h : H) : Lp ℝ 2 ν := ∑' i, y h i
  let U (n : ℕ) (h : H) : Lp ℝ 2 ν := ∑ i ∈ Finset.range n, y h i
  let G (h : H) (w : (i : ℕ) → S i) := V h w + c h
  have hU (h : H) : Tendsto (fun n => U n h) atTop (𝓝 (V h)) := by
    obtain ⟨Y,hY,hL⟩ := infinitePi_centered_L2 P (X h) (mX h) (hX h) (hc h) (hS h)
    have e : V h = Y := hY.tsum_eq
    simpa only [e] using hL
  have aeCut (h : H) (n : ℕ) : (fun w => U n h w + d h n) =ᵐ[ν] cutoffLog X d h n := by
    have he (i : ℕ) : (y h i : ((i : ℕ) → S i) → ℝ) =ᵐ[ν] fun w => X h i (w i) :=
      MemLp.coeFn_toLp _
    have hall : ∀ᵐ w ∂ν, ∀ i, y h i w = X h i (w i) := ae_all_iff.mpr he
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n) (y h),hall] with w hw hwi
    change U n h w + d h n = (∑ i ∈ Finset.range n, X h i (w i)) + d h n
    rw [show U n h w = _ from hw]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hwi i
  have mCut (h : H) (n : ℕ) : Measurable (cutoffLog X d h n) :=
    (Finset.measurable_sum _ (fun i _ => (mX h i).comp (measurable_pi_apply i))).add measurable_const
  have hE (h : H) : Integrable (fun w => Real.exp (G h w)) ν ∧
      Tendsto (fun n => ∫ w, |Real.exp (cutoffLog X d h n w)-Real.exp (G h w)| ∂ν)
        atTop (𝓝 0) ∧ (∫ w, Real.exp (G h w) ∂ν) = 1 := by
    obtain ⟨p,hp,B,ip,Bp⟩ := moment h
    exact exp_L1_and_mean_one ν (cutoffLog X d h) (G h) (fun n => (mCut h n).aestronglyMeasurable)
      (i₁ h) (m₁ h) hp ip Bp ((Lp_real_shift_tendsto ν _ _ _ _ (hU h) (hd h)).congr_left (aeCut h))
  refine ⟨G, (fun h => (Lp.stronglyMeasurable (V h)).measurable.add measurable_const),
    fun h => (hE h).1, fun h => (hE h).2.2, fun h => (hE h).2.1, ?_⟩
  intro k a t
  have H := finite_grid_L2_characteristic ν (fun n i => U n (a i)) (fun i => V (a i))
    (fun n i => d (a i) n) (fun i => c (a i)) (fun i => hU (a i)) (fun i => hd (a i)) t
  refine H.congr ?_
  intro n
  congr 1
  apply Measure.map_congr
  have he : ∀ᵐ w ∂ν, ∀ i, U n (a i) w+d (a i) n = cutoffLog X d (a i) n w :=
    ae_all_iff.mpr fun i => aeCut (a i) n
  exact he.mono fun w hw => congrArg (WithLp.toLp 2) (funext hw)

end RareCommonLikelihood
