module

public import RareEntropyDrift
public import Mathlib.Analysis.Normed.Group.Tannery
public import ExcursionPerpetuityMomentsAtRoot

@[expose] public section

open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology ENNReal
namespace RareEntropyRegular
open ExcursionNonlinearStationary ExcursionStationaryApproximation ExcursionPerpetuityAtRoot

noncomputable def nPull (t : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n+1, b => b 0*(1+nPull t n (fun j => b (j+1)))/
      (1+t*nPull t n (fun j => b (j+1)))

theorem nPull_spec {t : ℝ} (n : ℕ) (b : ℕ → ℝ) :
    pull t n b = t*nPull t n b := by
  induction n generalizing b with
  | zero => simp [pull,nPull]
  | succ n ih =>
    rw [pull,nPull,ih]
    unfold step
    rw [← mul_div_assoc]
    ring

theorem nPull_zero_eq_affine (n : ℕ) (b : ℕ → ℝ) :
    nPull 0 n b = partialSum (fun (i : ℕ) (_ : Unit) => b i) (n+1) () - 1 := by
  induction n generalizing b with
  | zero => simp [nPull,partialSum]
  | succ n ih =>
    rw [nPull,affine_prefix_rec,ih]
    ring

theorem normalized_prefix_tendsto {ι : Type*} (l : Filter ι)
    (t : ι → ℝ) (ht : Tendsto t l (𝓝 0))
    (b : ι → ℕ → ℝ) (A : ℕ → ℝ)
    (hb : ∀ i, Tendsto (fun a => b a i) l (𝓝 (A i))) (n : ℕ) :
    Tendsto (fun a => nPull (t a) n (b a)) l (𝓝 (nPull 0 n A)) := by
  induction n generalizing b A with
  | zero => simpa only [nPull] using tendsto_const_nhds
  | succ n ih =>
    have hn := ih (fun a i => b a (i+1)) (fun i => A (i+1)) (fun i => hb (i+1))
    unfold nPull
    exact ((hb 0).mul (tendsto_const_nhds.add hn)).div
      (tendsto_const_nhds.add (ht.mul hn)) (by simp)

theorem affinePrefix_tendsto_sum (A : ℕ → ℝ)
    (hs : Summable (fun n => ∏ j ∈ Finset.range (n+1), A j)) :
    Tendsto (fun n => nPull 0 n A) atTop (𝓝 (∑' n, ∏ j ∈ Finset.range (n+1), A j)) := by
  have he (n : ℕ) :
      nPull 0 n A = ∑ k ∈ Finset.range n, ∏ j ∈ Finset.range (k+1), A j := by
    rw [nPull_zero_eq_affine,partialSum,Finset.sum_range_succ']
    simp
  simpa only [he] using hs.hasSum.tendsto_sum_nat

theorem normalized_pullback_convergence {ι : Type*} (l : Filter ι)
    (t : ι → ℝ) (ht : Tendsto t l (𝓝 0))
    (b : ι → ℕ → ℝ) (A bound : ℕ → ℝ)
    (hA : ∀ i, 0 ≤ A i)
    (hA_bound : ∀ i, A i ≤ bound i)
    (hb : ∀ i, Tendsto (fun a => b a i) l (𝓝 (A i)))
    (hvalid : ∀ᶠ a in l, t a ∈ Ioc (0:ℝ) 1 ∧ ∀ i, 0 ≤ b a i ∧ b a i ≤ bound i)
    (hs : Summable (fun n => ∏ j ∈ Finset.range (n+1), bound j)) :
    Tendsto (fun a => limit (t a) (b a) / t a) l
      (𝓝 (∑' n, ∏ j ∈ Finset.range (n+1), A j)) := by
  let P (B : ℕ → ℝ) (n : ℕ) := ∏ j ∈ Finset.range (n+1), B j
  let X (B : ℕ → ℝ) := ∑' n, P B n
  have hPm {B C : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (hBC : ∀ i, B i ≤ C i) (n : ℕ) :
      P B n ≤ P C n := Finset.prod_le_prod₀ (fun i _ => hB i) (fun i _ => hBC i)
  have hPn {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (n : ℕ) : 0 ≤ P B n :=
    Finset.prod_nonneg (fun i _ => hB i)
  have hsum {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (hBc : ∀ i, B i ≤ bound i) :
      Summable (P B) :=
    Summable.of_nonneg_of_le (hPn hB) (hPm hB hBc) hs
  have hlims : Tendsto (fun a => X (b a)) l (𝓝 (X A)) := by
    refine tendsto_tsum_of_dominated_convergence hs ?_ ?_
    · intro n
      exact tendsto_finsetProd _ (fun i _ => hb i)
    · filter_upwards [hvalid] with a ha i
      rw [Real.norm_eq_abs,abs_of_nonneg (hPn (fun j => (ha.2 j).1) i)]
      exact hPm (fun j => (ha.2 j).1) (fun j => (ha.2 j).2) i
  have hupper : ∀ᶠ a in l, limit (t a) (b a)/t a ≤ X (b a) := by
    filter_upwards [hvalid] with a ha
    have hbn (j) := (ha.2 j).1
    have htc : t a ∈ Icc (0:ℝ) 1 := ⟨ha.1.1.le,ha.1.2⟩
    have hlim := pull_tendsto htc (b a) hbn
    have hsum' := hsum hbn (fun j => (ha.2 j).2)
    have htendA := affinePrefix_tendsto_sum (b a) hsum'
    apply (div_le_iff₀ ha.1.1).2
    rw [mul_comm (X (b a))]
    exact le_of_tendsto_of_tendsto' hlim (htendA.const_mul (t a)) (fun n => by
      change _ ≤ t a * nPull 0 n (b a)
      rw [nPull_zero_eq_affine]
      exact pull_le_affine_prefix htc (b a) hbn n)
  have hlow (n : ℕ) : ∀ᶠ a in l, nPull (t a) n (b a) ≤ limit (t a) (b a)/t a := by
    filter_upwards [hvalid] with a ha
    have htc : t a ∈ Icc (0:ℝ) 1 := ⟨ha.1.1.le,ha.1.2⟩
    have hbn (j) := (ha.2 j).1
    apply (le_div_iff₀ ha.1.1).2
    rw [mul_comm, ← nPull_spec]
    unfold limit
    exact le_ciSup ⟨b a 0, fun _ ⟨m,hm⟩ => hm ▸ pull_le_head htc m (b a) hbn⟩ n
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hup := (Metric.tendsto_nhds.mp hlims) (ε/2) (by positivity)
  have hlim0 := affinePrefix_tendsto_sum A (hsum hA hA_bound)
  obtain ⟨n,hn⟩ := ((Metric.tendsto_nhds.mp hlim0) (ε/2) (by positivity)).exists
  have hdown := (Metric.tendsto_nhds.mp (normalized_prefix_tendsto l t ht b A hb n))
    (ε/2) (by positivity)
  filter_upwards [hup,hdown,hupper,hlow n] with a hu hd hU hD
  rw [Real.dist_eq,abs_lt] at hu hd hn ⊢
  exact ⟨by linarith [hd.1,hn.1], by linarith [hu.2]⟩

theorem iid_affine_square_envelope {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (B i)) (hn : ∀ i w, 0 ≤ B i w)
    (hi : iIndepFun B μ)
    (r₁ r₂ : ℝ≥0∞) (hr₁ : r₁ < 1) (hr₂ : r₂ < 1)
    (h₁ : ∀ i, (∫⁻ w, ENNReal.ofReal (B i w) ∂μ) = r₁)
    (h₂ : ∀ i, (∫⁻ w, ENNReal.ofReal ((B i w)^2) ∂μ) = r₂) :
    let P := fun n w => ∏ i ∈ Finset.range (n+1), B i w
    (∀ᵐ w ∂μ, Summable (fun n => P n w)) ∧
      Integrable (fun w => (∑' n, P n w)^2) μ := by
  dsimp only
  let P := fun n w => ∏ i ∈ Finset.range (n+1), B i w
  have hPm (n) : Measurable (P n) := Finset.measurable_prod _ (fun i _ => hm i)
  have hPn (n w) : 0 ≤ P n w := Finset.prod_nonneg (fun i _ => hn i w)
  have hP1 (n) : (∫⁻ w, ENNReal.ofReal (P n w) ∂μ) = r₁^(n+1) := by
    simpa only [P,Real.rpow_one] using
      ExcursionPrefixAE.iid_prefix_moment μ B 1 zero_le_one hm hn hi r₁
        (by simpa only [Real.rpow_one] using h₁) (n+1)
  have hP2 (n) : (∫⁻ w, ENNReal.ofReal (P n w^(2:ℝ)) ∂μ) = r₂^(n+1) := by
    exact ExcursionPrefixAE.iid_prefix_moment μ B 2 (by norm_num) hm hn hi r₂
      (by simpa only [show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast] using h₂) (n+1)
  constructor
  · apply ExcursionPrefixAE.prefix_exists_of_fractional_moments μ P 1 zero_le_one le_rfl hPm hPn
    simp_rw [Real.rpow_one,hP1]
    rw [ENNReal.tsum_geometric_add_one]
    exact ENNReal.mul_ne_top (ne_top_of_lt hr₁)
      (ENNReal.inv_ne_top.mpr (fun h => (not_le_of_gt hr₁) (tsub_eq_zero_iff_le.mp h)))
  · have hh := ExcursionLp.integrable_rpow_tsum_geometric μ 2 (by norm_num) P hPm hPn r₂ hr₂
      (fun n => by rw [hP2,pow_succ]; exact mul_le_of_le_one_right' hr₂.le)
    simpa only [P,show (2:ℝ)=(↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hh

end RareEntropyRegular
