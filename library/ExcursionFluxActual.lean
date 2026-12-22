module

public import ExcursionFluxPotential
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import ExcursionLogRemainderFTC

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace ExcursionFluxKernel
theorem up_mass (F : Measure ℝ) [SFinite F] :
    (∫⁻ u in Iic (0:ℝ), F (Ioi (-u))) = ∫⁻ w, ENNReal.ofReal w ∂F := by
  let H : ℝ → ℝ → ℝ≥0∞ := fun u w => (Ioi (-u)).indicator (fun _ => 1) w
  have hm : Measurable (Function.uncurry H) := by
    exact measurable_const.indicator (measurableSet_lt measurable_fst.neg measurable_snd)
  calc
    _ = ∫⁻ u in Iic (0:ℝ), ∫⁻ w, H u w ∂F := by
      apply lintegral_congr
      intro u
      simp [H, lintegral_indicator_const measurableSet_Ioi]
    _ = ∫⁻ w, (∫⁻ u in Iic (0:ℝ), H u w) ∂F :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro w
      have h : (fun u => H u w) = (Ioi (-w)).indicator (fun _ => 1) := by
        funext u
        have he : -u < w ↔ -w < u := by constructor <;> intro q <;> linarith
        simp only [H, indicator, mem_Ioi, he]
      rw [h, lintegral_indicator_const measurableSet_Ioi, one_mul,
        Measure.restrict_apply measurableSet_Ioi, Ioi_inter_Iic, Real.volume_Ioc]
      simp
theorem down_mass (F : Measure ℝ) [SFinite F] :
    (∫⁻ u in Ioi (0:ℝ), F (Iic (-u))) = ∫⁻ w, ENNReal.ofReal (-w) ∂F := by
  let H : ℝ → ℝ → ℝ≥0∞ := fun u w => (Iic (-u)).indicator (fun _ => 1) w
  have hm : Measurable (Function.uncurry H) := by
    exact measurable_const.indicator (measurableSet_le measurable_snd measurable_fst.neg)
  calc
    _ = ∫⁻ u in Ioi (0:ℝ), ∫⁻ w, H u w ∂F := by
      apply lintegral_congr
      intro u
      simp [H, lintegral_indicator_const measurableSet_Iic]
    _ = ∫⁻ w, (∫⁻ u in Ioi (0:ℝ), H u w) ∂F :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro w
      have h : (fun u => H u w) = (Iic (-w)).indicator (fun _ => 1) := by
        funext u
        have he : w ≤ -u ↔ u ≤ -w := by constructor <;> intro q <;> linarith
        simp only [H, indicator, mem_Iic, he]
      rw [h, lintegral_indicator_const measurableSet_Iic, one_mul,
        Measure.restrict_apply measurableSet_Iic, inter_comm, Ioi_inter_Iic, Real.volume_Ioc]
      simp
end ExcursionFluxKernel

namespace ExcursionFluxKernel
open Filter
open scoped Topology

theorem density_finite {X : Type*} (l : Filter X) [l.NeBot]
    (up down : X → ℝ) (c a b : ℝ)
    (hflux : ∀ x, up x = 1 + down x)
    (hu : Tendsto up l (𝓝 (c*a))) (hd : Tendsto down l (𝓝 (c*b))) :
    c*(a-b) = 1 := by
  have h := hu.sub hd
  have H : Tendsto (fun _ : X => (1:ℝ)) l (𝓝 (c*a-c*b)) := by
    apply h.congr'
    filter_upwards with x
    rw [hflux x, add_sub_cancel_right]
  linear_combination (tendsto_nhds_unique H tendsto_const_nhds)

theorem density_infinite {X : Type*} (l : Filter X) [l.NeBot]
    (trunc : ℕ → X → ℝ) (down : X → ℝ) (m : ℕ → ℝ) (c b : ℝ) (hc : 0 ≤ c)
    (hflux : ∀ n x, trunc n x ≤ 1 + down x)
    (htrunc : ∀ n, Tendsto (trunc n) l (𝓝 (c*m n)))
    (hd : Tendsto down l (𝓝 (c*b))) (hm : Tendsto m atTop atTop) :
    c = 0 := by
  by_contra h
  have hc' : 0 < c := lt_of_le_of_ne hc (Ne.symm h)
  obtain ⟨n,hn⟩ := ((tendsto_atTop.1 hm) ((1+c*b+1)/c)).exists
  have hle := le_of_tendsto_of_tendsto (htrunc n) (tendsto_const_nhds.add hd)
    (Filter.Eventually.of_forall (hflux n))
  have hj := (div_le_iff₀ hc').1 hn
  nlinarith
end ExcursionFluxKernel

namespace ExcursionFluxKernel
noncomputable def smoothKernel (φ q : ℝ → ℝ≥0∞) (x : ℝ) :=
  ∫⁻ y, φ y * q (x+y)

theorem smoothKernel_mass (φ q : ℝ → ℝ≥0∞) (hφ : Measurable φ) (hq : Measurable q) :
    (∫⁻ x, smoothKernel φ q x) = (∫⁻ y, φ y) * ∫⁻ x, q x := by
  have hm : Measurable (Function.uncurry (fun x y : ℝ => φ y * q (x+y))) :=
    (hφ.comp measurable_snd).mul (hq.comp (measurable_fst.add measurable_snd))
  unfold smoothKernel
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hh (y : ℝ) : (∫⁻ x, φ y * q (x+y)) = φ y * ∫⁻ x, q (x+y) :=
    lintegral_const_mul _ (hq.comp (measurable_id.add measurable_const))
  simp_rw [hh]
  have h (y : ℝ) : (∫⁻ x, q (x+y)) = ∫⁻ x, q x :=
    (measurePreserving_add_right (volume : Measure ℝ) y).lintegral_comp_emb
      (MeasurableEquiv.addRight y).measurableEmbedding q
  simp_rw [h]
  rw [lintegral_mul_const _ hφ]

theorem smoothKernel_flux (U : Measure ℝ) [SFinite U] (φ q : ℝ → ℝ≥0∞)
    (hφ : Measurable φ) (hq : Measurable q) (x : ℝ) :
    (∫⁻ y, φ y * (∫⁻ w, q (x+y-w) ∂U)) =
      ∫⁻ w, smoothKernel φ q (x-w) ∂U := by
  have hq' (y : ℝ) : Measurable (fun w : ℝ => q (x+y-w)) :=
    hq.comp (measurable_const.sub measurable_id)
  simp_rw [← lintegral_const_mul _ (hq' _)]
  have hm : Measurable (Function.uncurry (fun y w : ℝ => φ y * q (x+y-w))) :=
    (hφ.comp measurable_fst).mul (hq.comp ((measurable_const.add measurable_fst).sub measurable_snd))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [smoothKernel, show ∀ y w : ℝ, x+y-w = x-w+y by intros; ring]
end ExcursionFluxKernel

namespace ExcursionFluxKernel
theorem smoothKernel_normalized_flux (U : Measure ℝ) [SFinite U]
    (φ qp qm : ℝ → ℝ≥0∞) (hφ : Measurable φ) (hp : Measurable qp) (hm : Measurable qm)
    (hunit : (∫⁻ y, φ y) = 1) (x : ℝ)
    (hflux : ∀ y, φ y ≠ 0 →
      (∫⁻ w, qp (x+y-w) ∂U) = 1 + (∫⁻ w, qm (x+y-w) ∂U)) :
    (∫⁻ w, smoothKernel φ qp (x-w) ∂U) =
      1 + ∫⁻ w, smoothKernel φ qm (x-w) ∂U := by
  rw [← smoothKernel_flux U φ qp hφ hp, ← smoothKernel_flux U φ qm hφ hm, ← hunit,
    ← lintegral_add_left hφ]
  apply lintegral_congr
  intro y
  by_cases hy : φ y = 0
  · simp [hy]
  · rw [hflux y hy, mul_add, mul_one]
end ExcursionFluxKernel

namespace ExcursionFluxKernel

noncomputable def smoothReflected (U : Measure ℝ) (φ : ℝ → ℝ≥0∞) (x : ℝ) :=
  ∫⁻ w, φ (w-x) ∂U

theorem smoothKernel_reflect_assoc (U : Measure ℝ) [SFinite U]
    (φ q : ℝ → ℝ≥0∞) (hφ : Measurable φ) (hq : Measurable q) (x : ℝ) :
    (∫⁻ w, smoothKernel φ q (x-w) ∂U) =
      ∫⁻ t, q t * smoothReflected U φ (x-t) := by
  let g : ℝ → ℝ → ℝ≥0∞ := fun t w => q t * φ (w-(x-t))
  have hg : Measurable (Function.uncurry g) :=
    (hq.comp measurable_fst).mul (hφ.comp (measurable_snd.sub (measurable_const.sub measurable_fst)))
  calc
    _ = ∫⁻ w, ∫⁻ t, g t w ∂volume ∂U := by
      apply lintegral_congr
      intro w
      unfold smoothKernel
      have h := (measurePreserving_add_right (volume : Measure ℝ) (x-w)).lintegral_comp_emb
        (MeasurableEquiv.addRight (x-w)).measurableEmbedding (fun t => g t w)
      rw [← h]
      apply lintegral_congr
      intro y
      change φ y * q (x-w+y) = q (y+(x-w)) * φ (w-(x-(y+(x-w))))
      rw [show w-(x-(y+(x-w))) = y by ring, add_comm (x-w) y, mul_comm]
    _ = ∫⁻ t, ∫⁻ w, g t w ∂U := (lintegral_lintegral_swap hg.aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro t
      unfold g smoothReflected
      have hh : Measurable (fun w : ℝ => φ (w-(x-t))) :=
        hφ.comp (measurable_id.sub measurable_const)
      exact lintegral_const_mul _ hh
end ExcursionFluxKernel

namespace ExcursionFluxKernel
open Filter
open scoped Topology

theorem subsequence_flux_limit
    (q H : ℝ → ℝ) (hq : Integrable q) (hH : Measurable H)
    (v : ℕ → ℝ) (M c : ℝ) (hbound : ∀ x, |H x| ≤ M)
    (htranslate : ∀ z : ℝ, Tendsto (fun n => H (v n+z)) atTop (𝓝 c)) :
    Tendsto (fun n => ∫ t, q t * H (v n-t)) atTop (𝓝 (c*(∫ t, q t))) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (l := atTop)
    (F := fun (n : ℕ) t => q t * H (v n-t)) (f := fun t => c*q t)
    (fun t => M*|q t|)
    (Filter.Eventually.of_forall (fun n => hq.aestronglyMeasurable.mul
      (hH.comp (measurable_const.sub measurable_id)).aestronglyMeasurable))
    (Filter.Eventually.of_forall (fun n => Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hbound _) (abs_nonneg _))))
    (hq.abs.const_mul M)
    (Filter.Eventually.of_forall (fun t => by
      rw [mul_comm c]
      exact tendsto_const_nhds.mul (by simpa only [sub_eq_add_neg] using htranslate (-t))))
  rw [integral_const_mul] at h
  exact h

end ExcursionFluxKernel

namespace ExcursionFluxKernel
theorem smoothKernel_real_assoc (U : Measure ℝ) [SFinite U]
    (φ q H : ℝ → ℝ) (hφ : Measurable φ) (hqM : Measurable q) (hq : Integrable q)
    (hH : Measurable H) (hqN : ∀ t, 0 ≤ q t) (hHN : ∀ t, 0 ≤ H t)
    (M : ℝ) (hM : ∀ t, H t ≤ M)
    (hHdef : ∀ z, ENNReal.ofReal (H z) =
      smoothReflected U (fun y => ENNReal.ofReal (φ y)) z) (x : ℝ) :
    (∫⁻ w, smoothKernel (fun y => ENNReal.ofReal (φ y))
      (fun y => ENNReal.ofReal (q y)) (x-w) ∂U) =
      ENNReal.ofReal (∫ t, q t * H (x-t)) := by
  rw [smoothKernel_reflect_assoc U _ _ hφ.ennreal_ofReal hqM.ennreal_ofReal]
  have hi : Integrable (fun t => q t * H (x-t)) :=
    (hq.const_mul M).mono'
      (hq.aestronglyMeasurable.mul
        (hH.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hqN t) (hHN _)), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM _) (hqN t)))
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun t => mul_nonneg (hqN t) (hHN _)))]
  apply lintegral_congr
  intro t
  rw [← hHdef, ENNReal.ofReal_mul (hqN t)]
end ExcursionFluxKernel

namespace ExcursionFluxKernel
open ExcursionFluxPotential

noncomputable def upReal (F : Measure ℝ) (s : ℝ) : ℝ := (upKernel F (-s)).toReal
noncomputable def downReal (F : Measure ℝ) (s : ℝ) : ℝ := (downKernel F (-s)).toReal

theorem actualKernels_measurable (F : Measure ℝ) :
    Measurable (upKernel F) ∧ Measurable (downKernel F) := by
  have hu : Measurable (fun s : ℝ => F (Ioi (-s))) :=
    (show Monotone (fun s : ℝ => F (Ioi (-s))) by
      intro a b hab
      exact measure_mono (Ioi_subset_Ioi (neg_le_neg hab))).measurable
  have hd : Measurable (fun s : ℝ => F (Iic (-s))) :=
    (show Antitone (fun s : ℝ => F (Iic (-s))) by
      intro a b hab
      exact measure_mono (Iic_subset_Iic.mpr (neg_le_neg hab))).measurable
  exact ⟨hu.indicator measurableSet_Iic, hd.indicator (measurableSet_Ioi (a := (0:ℝ)))⟩

theorem realKernels_match (F : Measure ℝ) [IsFiniteMeasure F] (s : ℝ) :
    ENNReal.ofReal (upReal F s) = upKernel F (-s) ∧
      ENNReal.ofReal (downReal F s) = downKernel F (-s) := by
  constructor <;> apply ENNReal.ofReal_toReal
  · unfold upKernel
    split <;> simp [measure_ne_top]
  · unfold downKernel
    split <;> simp [measure_ne_top]

theorem actual_up_mass (F : Measure ℝ) [SFinite F] :
    (∫⁻ u, upKernel F u) = ∫⁻ w, ENNReal.ofReal w ∂F := by
  rw [← up_mass F]
  exact lintegral_indicator measurableSet_Iic _

theorem actual_down_mass (F : Measure ℝ) [SFinite F] :
    (∫⁻ u, downKernel F u) = ∫⁻ w, ENNReal.ofReal (-w) ∂F := by
  rw [← down_mass F]
  exact lintegral_indicator (measurableSet_Ioi (a := (0:ℝ))) (fun u => F (Iic (-u)))

end ExcursionFluxKernel

namespace ExcursionFluxKernel
open ExcursionFluxPotential

theorem actual_flux_mass_real (F : Measure ℝ) [IsFiniteMeasure F]
    (hi : Integrable (fun t : ℝ => t) F) :
    Integrable (upReal F) ∧ Integrable (downReal F) ∧
      (∫ t, upReal F t) - (∫ t, downReal F t) = ∫ t, t ∂F := by
  have huM : Measurable (upReal F) :=
    (actualKernels_measurable F).1.ennreal_toReal.comp measurable_neg
  have hdM : Measurable (downReal F) :=
    (actualKernels_measurable F).2.ennreal_toReal.comp measurable_neg
  have huN : ∀ t, 0 ≤ upReal F t := fun _ => ENNReal.toReal_nonneg
  have hdN : ∀ t, 0 ≤ downReal F t := fun _ => ENNReal.toReal_nonneg
  have hu : (∫⁻ t, ENNReal.ofReal (upReal F t)) = ∫⁻ w, ENNReal.ofReal (max w 0) ∂F := by
    simp_rw [(fun t => (realKernels_match F t).1)]
    rw [← lintegral_map (actualKernels_measurable F).1 measurable_neg,
      Measure.map_neg_eq_self, actual_up_mass]
    exact lintegral_congr (fun w => by simp)
  have hd : (∫⁻ t, ENNReal.ofReal (downReal F t)) = ∫⁻ w, ENNReal.ofReal (max (-w) 0) ∂F := by
    simp_rw [(fun t => (realKernels_match F t).2)]
    rw [← lintegral_map (actualKernels_measurable F).2 measurable_neg,
      Measure.map_neg_eq_self, actual_down_mass]
    exact lintegral_congr (fun w => by simp)
  have hp : Integrable (fun w : ℝ => max w 0) F := hi.sup (integrable_zero _ _ _)
  have hm : Integrable (fun w : ℝ => max (-w) 0) F := hi.neg.sup (integrable_zero _ _ _)
  have hpN : 0 ≤ᵐ[F] (fun w : ℝ => max w 0) := Filter.Eventually.of_forall (fun _ => le_max_right _ _)
  have hmN : 0 ≤ᵐ[F] (fun w : ℝ => max (-w) 0) := Filter.Eventually.of_forall (fun _ => le_max_right _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hp hpN] at hu
  rw [← ofReal_integral_eq_lintegral_ofReal hm hmN] at hd
  have hU : Integrable (upReal F) :=
    ⟨huM.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall huN)).mpr
      (hu ▸ ENNReal.ofReal_lt_top)⟩
  have hD : Integrable (downReal F) :=
    ⟨hdM.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hdN)).mpr
      (hd ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨hU,hD,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall huN) huM.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hdN) hdM.aestronglyMeasurable,
    hu, hd, ENNReal.toReal_ofReal (integral_nonneg_of_ae hpN),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hmN), ← integral_sub hp hm]
  congr 1
  funext w
  rcases le_total w 0 with h | h
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]

end ExcursionFluxKernel

namespace ExcursionFluxKernel
open ExcursionFluxPotential Filter
open scoped Topology

theorem density_actual_finite
    (F U : Measure ℝ) [IsFiniteMeasure F] [SFinite U]
    (hmean : Integrable (fun t : ℝ => t) F)
    (φ H : ℝ → ℝ) (hφ : Measurable φ) (hiφ : Integrable φ)
    (hφN : ∀ t, 0 ≤ φ t) (hH : Measurable H) (hHN : ∀ t, 0 ≤ H t)
    (hHdef : ∀ z, ENNReal.ofReal (H z) =
      smoothReflected U (fun y => ENNReal.ofReal (φ y)) z)
    (v : ℕ → ℝ) (M c : ℝ) (hbound : ∀ x, H x ≤ M)
    (htranslate : ∀ z : ℝ, Tendsto (fun n => H (v n+z)) atTop (𝓝 c))
    (hflux : ∀ᶠ n : ℕ in atTop, ∀ y, φ y ≠ 0 →
      (∫⁻ w, upKernel F (w-(v n+y)) ∂U) =
        1+(∫⁻ w, downKernel F (w-(v n+y)) ∂U)) :
    c * (∫ t, t ∂F) = ∫ t, φ t := by
  let p := upReal F
  let q := downReal F
  let w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (φ t)
  let P : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (p t)
  let Q : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (q t)
  obtain ⟨hpI,hqI,hmu⟩ := actual_flux_mass_real F hmean
  have hpM : Measurable p := (actualKernels_measurable F).1.ennreal_toReal.comp measurable_neg
  have hqM : Measurable q := (actualKernels_measurable F).2.ennreal_toReal.comp measurable_neg
  have hpN : ∀ t, 0 ≤ p t := fun _ => ENNReal.toReal_nonneg
  have hqN : ∀ t, 0 ≤ q t := fun _ => ENNReal.toReal_nonneg
  have hb : ∀ t, |H t| ≤ M := fun t => (abs_of_nonneg (hHN t)).symm ▸ hbound t
  have hup := subsequence_flux_limit p H hpI hH v M c hb htranslate
  have hdn := subsequence_flux_limit q H hqI hH v M c hb htranslate
  have hs : ∀ᶠ n : ℕ in atTop, (∫ t, p t * H (v n-t)) =
      (∫ t, φ t) + (∫ t, q t * H (v n-t)) := by
    filter_upwards [hflux] with n hn
    have hF : (∫⁻ y, w y * (∫⁻ u, P (v n+y-u) ∂U)) =
        (∫⁻ y, w y) + ∫⁻ y, w y * (∫⁻ u, Q (v n+y-u) ∂U) := by
      rw [← lintegral_add_left hφ.ennreal_ofReal]
      apply lintegral_congr
      intro y
      by_cases hy : φ y = 0
      · simp [w,hy]
      · have h₁ : (∫⁻ u, P (v n+y-u) ∂U) = ∫⁻ u, upKernel F (u-(v n+y)) ∂U := by
          apply lintegral_congr
          intro u
          simpa only [P,p,neg_sub] using (realKernels_match F (v n+y-u)).1
        have h₂ : (∫⁻ u, Q (v n+y-u) ∂U) = ∫⁻ u, downKernel F (u-(v n+y)) ∂U := by
          apply lintegral_congr
          intro u
          simpa only [Q,q,neg_sub] using (realKernels_match F (v n+y-u)).2
        rw [h₁,h₂,hn y hy,mul_add,mul_one]
    rw [smoothKernel_flux U w P hφ.ennreal_ofReal hpM.ennreal_ofReal,
        smoothKernel_flux U w Q hφ.ennreal_ofReal hqM.ennreal_ofReal,
      smoothKernel_real_assoc U φ p H hφ hpM hpI hH hpN hHN M hbound hHdef,
      smoothKernel_real_assoc U φ q H hφ hqM hqI hH hqN hHN M hbound hHdef,
      ← ofReal_integral_eq_lintegral_ofReal hiφ (Filter.Eventually.of_forall hφN),
      ← ENNReal.ofReal_add (integral_nonneg hφN)
        (integral_nonneg (fun t => mul_nonneg (hqN t) (hHN _)))] at hF
    have hh := congrArg ENNReal.toReal hF
    rwa [ENNReal.toReal_ofReal (integral_nonneg (fun t => mul_nonneg (hpN t) (hHN _))),
      ENNReal.toReal_ofReal (add_nonneg (integral_nonneg hφN)
        (integral_nonneg (fun t => mul_nonneg (hqN t) (hHN _))))] at hh
  have hh := (tendsto_const_nhds.add hdn).congr' (hs.mono (fun _ hn => hn.symm))
  have he := tendsto_nhds_unique hup hh
  rw [← hmu]
  linarith [he]

end ExcursionFluxKernel

namespace ExcursionFluxKernel
open ExcursionFluxPotential Filter
open scoped Topology
theorem density_actual_infinite
    (F U : Measure ℝ) [IsFiniteMeasure F] [SFinite U]
    (hdown : Integrable (downReal F))
    (p : ℕ → ℝ → ℝ) (hpM : ∀ n, Measurable (p n)) (hpI : ∀ n, Integrable (p n))
    (hpN : ∀ n t, 0 ≤ p n t) (hp_le : ∀ n t, p n t ≤ upReal F t)
    (hpInf : Tendsto (fun n => ∫ t, p n t) atTop atTop)
    (φ H : ℝ → ℝ) (hφ : Measurable φ) (hiφ : Integrable φ)
    (hφN : ∀ t, 0 ≤ φ t) (hH : Measurable H) (hHN : ∀ t, 0 ≤ H t)
    (hHdef : ∀ z, ENNReal.ofReal (H z) =
      smoothReflected U (fun y => ENNReal.ofReal (φ y)) z)
    (v : ℕ → ℝ) (M c : ℝ) (hbound : ∀ x, H x ≤ M)
    (htranslate : ∀ z : ℝ, Tendsto (fun n => H (v n+z)) atTop (𝓝 c))
    (hflux : ∀ᶠ n : ℕ in atTop, ∀ y, φ y ≠ 0 →
      (∫⁻ w, upKernel F (w-(v n+y)) ∂U) =
        1+(∫⁻ w, downKernel F (w-(v n+y)) ∂U)) :
    c = 0 := by
  have hc : 0 ≤ c := le_of_tendsto_of_tendsto tendsto_const_nhds (htranslate 0)
    (Filter.Eventually.of_forall (fun n => hHN (v n+0)))
  let q := downReal F
  let w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (φ t)
  let P : ℕ → ℝ → ℝ≥0∞ := fun n t => ENNReal.ofReal (p n t)
  let Q : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (q t)
  have hqM : Measurable q := (actualKernels_measurable F).2.ennreal_toReal.comp measurable_neg
  have hqN : ∀ t, 0 ≤ q t := fun _ => ENNReal.toReal_nonneg
  have hb : ∀ t, |H t| ≤ M := fun t => (abs_of_nonneg (hHN t)).symm ▸ hbound t
  have hup (n : ℕ) := subsequence_flux_limit (p n) H (hpI n) hH v M c hb htranslate
  have hdn := subsequence_flux_limit q H hdown hH v M c hb htranslate
  have hs (j : ℕ) : ∀ᶠ n : ℕ in atTop, (∫ t, p j t * H (v n-t)) ≤
      (∫ t, φ t) + (∫ t, q t * H (v n-t)) := by
    filter_upwards [hflux] with n hn
    have hF : (∫⁻ y, w y * (∫⁻ u, P j (v n+y-u) ∂U)) ≤
        (∫⁻ y, w y) + ∫⁻ y, w y * (∫⁻ u, Q (v n+y-u) ∂U) := by
      rw [← lintegral_add_left hφ.ennreal_ofReal]
      apply lintegral_mono
      intro y
      by_cases hy : φ y = 0
      · simp [w,hy]
      · have h₁ : (∫⁻ u, P j (v n+y-u) ∂U) ≤ ∫⁻ u, upKernel F (u-(v n+y)) ∂U := by
          apply lintegral_mono
          intro u
          change P j (v n+y-u) ≤ upKernel F (u-(v n+y))
          simpa only [P, (realKernels_match F (v n+y-u)).1, neg_sub] using
            ENNReal.ofReal_le_ofReal (hp_le j (v n+y-u))
        have h₂ : (∫⁻ u, Q (v n+y-u) ∂U) = ∫⁻ u, downKernel F (u-(v n+y)) ∂U := by
          apply lintegral_congr
          intro u
          simpa only [Q,q,neg_sub] using (realKernels_match F (v n+y-u)).2
        change w y * (∫⁻ u, P j (v n+y-u) ∂U) ≤ w y + w y * (∫⁻ u, Q (v n+y-u) ∂U)
        calc
          _ ≤ w y * (∫⁻ u, upKernel F (u-(v n+y)) ∂U) := by gcongr
          _ = _ := by rw [hn y hy, ← h₂, mul_add, mul_one]
    rw [smoothKernel_flux U w (P j) hφ.ennreal_ofReal (hpM j).ennreal_ofReal,
        smoothKernel_flux U w Q hφ.ennreal_ofReal hqM.ennreal_ofReal,
      smoothKernel_real_assoc U φ (p j) H hφ (hpM j) (hpI j) hH (hpN j) hHN M hbound hHdef,
      smoothKernel_real_assoc U φ q H hφ hqM hdown hH hqN hHN M hbound hHdef,
      ← ofReal_integral_eq_lintegral_ofReal hiφ (Filter.Eventually.of_forall hφN),
      ← ENNReal.ofReal_add (integral_nonneg hφN)
        (integral_nonneg (fun t => mul_nonneg (hqN t) (hHN _)))] at hF
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hF
    rwa [ENNReal.toReal_ofReal (integral_nonneg (fun t => mul_nonneg (hpN j t) (hHN _))),
      ENNReal.toReal_ofReal (add_nonneg (integral_nonneg hφN)
        (integral_nonneg (fun t => mul_nonneg (hqN t) (hHN _))))] at hh
  by_contra hne
  have hc' : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
  obtain ⟨j,hj⟩ := ((tendsto_atTop.1 hpInf) (((∫ t, φ t)+c*(∫ t, q t)+1)/c)).exists
  have hle := le_of_tendsto_of_tendsto (hup j) (tendsto_const_nhds.add hdn) (hs j)
  have hj' := (div_le_iff₀ hc').1 hj
  nlinarith

end ExcursionFluxKernel

namespace ExcursionFluxKernel
open ExcursionFluxPotential Filter
open scoped Topology
noncomputable def truncateUp (F : Measure ℝ) (n : ℕ) : ℝ → ℝ :=
  (Icc (-(n:ℝ)) (n:ℝ)).indicator (upReal F)

theorem actual_truncations (F : Measure ℝ) [IsProbabilityMeasure F]
    (hInf : (∫⁻ w, ENNReal.ofReal w ∂F) = ⊤) :
    (∀ n, Measurable (truncateUp F n)) ∧
    (∀ n, Integrable (truncateUp F n)) ∧
    (∀ n t, 0 ≤ truncateUp F n t) ∧
    (∀ n t, truncateUp F n t ≤ upReal F t) ∧
    Tendsto (fun n => ∫ t, truncateUp F n t) atTop atTop := by
  have hpM : Measurable (upReal F) :=
    (actualKernels_measurable F).1.ennreal_toReal.comp measurable_neg
  have hm (n : ℕ) : Measurable (truncateUp F n) := hpM.indicator measurableSet_Icc
  have hn (n : ℕ) (t : ℝ) : 0 ≤ truncateUp F n t := by
    unfold truncateUp
    by_cases h : t ∈ Icc (-(n:ℝ)) (n:ℝ) <;> simp [h, upReal, ENNReal.toReal_nonneg]
  have hle (n : ℕ) (t : ℝ) : truncateUp F n t ≤ upReal F t := by
    unfold truncateUp
    by_cases h : t ∈ Icc (-(n:ℝ)) (n:ℝ) <;> simp [h, upReal, ENNReal.toReal_nonneg]
  have hOne (t : ℝ) : upReal F t ≤ 1 := by
    unfold upReal upKernel
    split
    · have h := ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ⊤)
        (show F (Ioi (-(-t))) ≤ 1 by
          calc
            _ ≤ F univ := measure_mono (subset_univ _)
            _ = 1 := measure_univ)
      simpa using h
    · simp
  have hi (n : ℕ) : Integrable (truncateUp F n) := by
    apply (integrable_indicator_iff measurableSet_Icc).2
    exact (integrableOn_const (C := (1:ℝ)) (hs := by simp [Real.volume_Icc])).mono'
      hpM.aestronglyMeasurable (Filter.Eventually.of_forall (fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ upReal F t from ENNReal.toReal_nonneg)]
        exact hOne t))
  have hmono : Monotone (fun (n : ℕ) t => ENNReal.ofReal (truncateUp F n t)) := by
    intro a b hab t
    apply ENNReal.ofReal_le_ofReal
    have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
    by_cases ha : t ∈ Icc (-(a:ℝ)) (a:ℝ)
    · have hb : t ∈ Icc (-(b:ℝ)) (b:ℝ) :=
        ⟨(neg_le_neg hab').trans ha.1, ha.2.trans hab'⟩
      simp [truncateUp, ha, hb]
    · simpa [truncateUp,ha] using hn b t
  have hs : (⨆ n : ℕ, ENNReal.ofReal (∫ t, truncateUp F n t)) = ⊤ := by
    simp_rw [ofReal_integral_eq_lintegral_ofReal (hi _) (Filter.Eventually.of_forall (hn _))]
    rw [← lintegral_iSup (fun n => (hm n).ennreal_ofReal) hmono]
    have hEq (t : ℝ) : (⨆ n : ℕ, ENNReal.ofReal (truncateUp F n t)) =
        ENNReal.ofReal (upReal F t) := by
      obtain ⟨n,hn⟩ := exists_nat_gt |t|
      have ht : t ∈ Icc (-(n:ℝ)) (n:ℝ) := by
        have hc := abs_lt.1 hn
        exact ⟨hc.1.le,hc.2.le⟩
      apply le_antisymm (iSup_le fun j => ENNReal.ofReal_le_ofReal (hle j t))
      exact le_iSup_of_le n (by simp [truncateUp,ht])
    simp_rw [hEq, (fun t => (realKernels_match F t).1)]
    rw [← lintegral_map (actualKernels_measurable F).1 measurable_neg,
        Measure.map_neg_eq_self, actual_up_mass, hInf]
  refine ⟨hm,hi,hn,hle,tendsto_atTop.2 (fun C => ?_)⟩
  have hB : ∃ n : ℕ, ENNReal.ofReal C < ENNReal.ofReal (∫ t, truncateUp F n t) := by
    apply lt_iSup_iff.mp
    rw [hs]
    exact ENNReal.ofReal_lt_top
  obtain ⟨n,hB⟩ := hB
  filter_upwards [eventually_ge_atTop n] with j hj
  have hmj : ENNReal.ofReal (∫ t, truncateUp F n t) ≤ ENNReal.ofReal (∫ t, truncateUp F j t) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi n) (Filter.Eventually.of_forall (hn n)),
      ofReal_integral_eq_lintegral_ofReal (hi j) (Filter.Eventually.of_forall (hn j))]
    exact lintegral_mono (hmono hj)
  exact le_of_not_gt (fun hh => not_lt_of_ge (ENNReal.ofReal_le_ofReal hh.le) (hB.trans_le hmj))

end ExcursionFluxKernel

namespace ExcursionFluxKernel
open ExcursionFluxPotential Filter
open scoped Topology

theorem density_actual_infinite_moments
    (F U : Measure ℝ) [IsProbabilityMeasure F] [SFinite U]
    (hneg : (∫⁻ w, ENNReal.ofReal (-w) ∂F) < ⊤)
    (hpos : (∫⁻ w, ENNReal.ofReal w ∂F) = ⊤)
    (φ H : ℝ → ℝ) (hφ : Measurable φ) (hiφ : Integrable φ)
    (hφN : ∀ t, 0 ≤ φ t) (hH : Measurable H) (hHN : ∀ t, 0 ≤ H t)
    (hHdef : ∀ z, ENNReal.ofReal (H z) =
      smoothReflected U (fun y => ENNReal.ofReal (φ y)) z)
    (v : ℕ → ℝ) (M c : ℝ) (hbound : ∀ x, H x ≤ M)
    (htranslate : ∀ z : ℝ, Tendsto (fun n => H (v n+z)) atTop (𝓝 c))
    (hflux : ∀ᶠ n : ℕ in atTop, ∀ y, φ y ≠ 0 →
      (∫⁻ w, upKernel F (w-(v n+y)) ∂U) =
        1+(∫⁻ w, downKernel F (w-(v n+y)) ∂U)) :
    c = 0 := by
  have hdM : Measurable (downReal F) :=
    (actualKernels_measurable F).2.ennreal_toReal.comp measurable_neg
  have hd : Integrable (downReal F) := by
    refine ⟨hdM.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))).mpr ?_⟩
    change (∫⁻ t, ENNReal.ofReal (downReal F t) ∂volume) < ⊤
    simp_rw [(fun t => (realKernels_match F t).2)]
    rw [← lintegral_map (actualKernels_measurable F).2 measurable_neg,
      Measure.map_neg_eq_self, actual_down_mass]
    exact hneg
  obtain ⟨hpM,hpI,hpN,hp_le,hpInf⟩ := actual_truncations F hpos
  exact density_actual_infinite F U hd (truncateUp F) hpM hpI hpN hp_le hpInf
    φ H hφ hiφ hφN hH hHN hHdef v M c hbound htranslate hflux

end ExcursionFluxKernel
