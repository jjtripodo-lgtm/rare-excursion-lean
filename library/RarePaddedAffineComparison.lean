module

public import RareProductPaddingError
public import RarePhysicalGroupNormalize

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace RareAncillaryPadding
open RareGroupLikelihood RareGroupEnvelope RareActualCappedVisit RareRawStationaryBlock
variable {Y : Type*} [MeasurableSpace Y]

noncomputable def affine (r : Y → ℝ) (a q : ℝ) (n d : ℕ) (G : Finset ℕ) (y₀ : Y) (y : Fin n → Y) :=
  1+∑ i ∈ G, a*(single (canonicalWeight q d) (fun j : Fin (d+1) => (j:ℕ)+1) r i (extendWord y₀ n y)-1)

noncomputable def stationaryAffine (r : Y → ℝ) (a q : ℝ) (G : Finset ℕ) (w : ℕ → Y) :=
  1+∑ i ∈ G, a*(max 0 (Z ((1-q)/q) i (fun j => q*r (w j)))-1)

-- Bounded elaboration for the typed null padding and density identities.
set_option maxHeartbeats 650000 in
theorem padded_affine_factor {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (mr : Measurable r)
    (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    {a q : ℝ} (ha : 0≤a) (hq : 0<q) (hq1 : q<1)
    (n d : ℕ) (G : Finset ℕ) (y₀ : Y) (hfit : ∀ i∈G, i+(d+1)≤n)
    (haG : (G.card:ℝ)*a≤1/2) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let Q := Measure.pi (fun _ : Fin n => μ)
    let u (w : ℕ → Y) := affine r a q n d G y₀ (observedPrefix n w)
    let v := stationaryAffine r a q G
    (((Q.withDensity (fun y => ENNReal.ofReal (affine r a q n d G y₀ y))).prod P).map (append n) =
      P.withDensity (fun w => ENNReal.ofReal (u w))) ∧
    Integrable u P ∧ (∀ w, 0≤u w) ∧ (∫ w,u w ∂P)=1 ∧
    Integrable v P ∧ (∀ w, 0≤v w) ∧ (∫ w,v w ∂P)=1 ∧
      (∫ w, |u w-v w| ∂P) ≤ 2*(G.card:ℝ)*a*q^(d+1) := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let L := affine r a q n d G y₀
  let u (w : ℕ → Y) := L (observedPrefix n w)
  let v := stationaryAffine r a q G
  let A (j : ℕ) (w : ℕ → Y) := q*r (w j)
  let c := (1-q)/q
  let f (i : ℕ) (w : ℕ → Y) := Z c i (fun j => A j w)
  have mp := observedPrefix_law μ n
  obtain ⟨hL,iL,eL⟩ := physical_group_linear_density_normalized μ r ir hr h1 ha hq.le hq1.le n d G hfit y₀ haG
  have mExt : Measurable (extendWord y₀ n) := Measurable.of_eval fun k => by
    by_cases hk : k<n
    · simpa [extendWord,hk,Function.comp_def] using (measurable_pi_apply (⟨k,hk⟩ : Fin n) :
        Measurable (fun y : Fin n → Y => y ⟨k,hk⟩))
    · simp [extendWord,hk,measurable_const]
  have ms (i : ℕ) : Measurable (single (canonicalWeight q d) (fun j : Fin (d+1) => (j:ℕ)+1) r i) :=
    Finset.measurable_sum _ (fun l _ => measurable_const.mul (RareGroupComponentLp.measurable_visit r mr i ((l:ℕ)+1)))
  have mL : Measurable L :=
    measurable_const.add (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (((ms i).comp mExt).sub measurable_const))
  have ep : (((Measure.pi (fun _ : Fin n => μ)).withDensity (fun y => ENNReal.ofReal (L y))).prod P).map (append n) =
      P.withDensity (fun w => ENNReal.ofReal (u w)) := append_law μ n _ mL.ennreal_ofReal
  have eu : (∫ w, u w ∂P)=1 := by
    unfold u
    rw [← integral_map (f:=L) (φ:=observedPrefix n) mp.measurable.aemeasurable mL.aestronglyMeasurable,mp.map_eq]
    exact eL
  have iu : Integrable u P := mp.integrable_comp_of_integrable iL
  have hu (w : ℕ → Y) : 0≤u w := (by norm_num : (0:ℝ)≤1/2).trans (hL _)
  have mA (j : ℕ) : Measurable (A j) := (mr.comp (measurable_pi_apply j)).const_mul _
  have iA : iIndepFun A P := iIndepFun_infinitePi (X := fun _ => fun y => q*r y)
    (fun _ => mr.const_mul q)
  have hAn (j : ℕ) (w : ℕ → Y) : 0≤A j w := mul_nonneg hq.le (hr (w j))
  have hM (j : ℕ) : (∫⁻ w, ENNReal.ofReal (A j w) ∂P) = ENNReal.ofReal q := by
    have mm : Measurable (fun y : Y => ENNReal.ofReal (q*r y)) := (mr.const_mul q).ennreal_ofReal
    have me : Measurable (fun w : ℕ → Y => w j) := measurable_pi_apply j
    have hmap : Measure.map (fun w : ℕ → Y => w j) P = μ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).map_eq
    calc
      _ = ∫⁻ y, ENNReal.ofReal (q*r y) ∂Measure.map (fun w : ℕ → Y => w j) P :=
        (lintegral_map mm me).symm
      _ = ENNReal.ofReal q := by
        rw [hmap, ← ofReal_integral_eq_lintegral_ofReal (ir.const_mul q)
          (ae_of_all _ fun y => mul_nonneg hq.le (hr y)), integral_const_mul,h1,mul_one]
  have hf (i : ℕ) := single_visit_mean_one A mA iA hAn q hq hq1 hM i
  have hZ (i : ℕ) : ∀ᵐ w ∂P, 0≤f i w := by
    have hq' : ENNReal.ofReal q<1 := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).2 hq1
    have e := RareActualStripCost.positive_visit P (fun j => A (i+j))
      (fun j => mA (i+j)) (iA.precomp (g := fun j => i+j) (fun _ _ => Nat.add_left_cancel))
      (fun j => hAn (i+j)) _ hq' (fun j => hM (i+j)) (c := c)
      (div_nonneg (by linarith) hq.le)
    simpa only [f,Z,Nat.zero_add] using e
  have ie (i : ℕ) : Integrable (fun w => a*(max 0 (f i w)-1)) P := by
    have ii : Integrable (fun w => max 0 (f i w)) P := (hf i).1.congr
      ((hZ i).mono fun w hw => (max_eq_right hw).symm)
    exact (ii.sub (integrable_const 1)).const_mul a
  have ez (i : ℕ) : (∫ w, a*(max 0 (f i w)-1) ∂P)=0 := by
    rw [integral_congr_ae ((hZ i).mono fun w hw => by rw [max_eq_right hw]),
      integral_const_mul,integral_sub (hf i).1 (integrable_const 1),(hf i).2]
    simp
  have iv : Integrable v P := (integrable_const 1).add (integrable_finsetSum G (fun i _ => ie i))
  have ev : (∫ w,v w ∂P)=1 := by
    change (∫ w, 1+∑ i ∈ G, a*(max 0 (f i w)-1) ∂P)=1
    rw [integral_add (integrable_const 1) (integrable_finsetSum G (fun i _ => ie i)),
      integral_finsetSum _ (fun i _ => ie i), Finset.sum_eq_zero (fun i _ => ez i)]
    simp
  have hv (w : ℕ → Y) : 0≤v w := by
    change 0≤1+∑ i ∈ G, a*(max 0 (f i w)-1)
    have hh : ∑ _i ∈ G, -a ≤ ∑ i ∈ G, a*(max 0 (f i w)-1) :=
      Finset.sum_le_sum fun i _ => by linarith [mul_nonneg ha (le_max_left 0 (f i w))]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_neg] at hh
    linarith
  refine ⟨ep,iu,hu,eu,iv,hv,ev,?_⟩
  have eZ : ∀ᵐ w ∂P, ∀ i : ℕ, 0≤f i w := ae_all_iff.mpr hZ
  have hU (w : ℕ → Y) :
      u w = 1+∑ i ∈ G, a*(single (canonicalWeight q d) (fun j : Fin (d+1) => (j:ℕ)+1) r i w-1) := by
    unfold u L affine
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 2
    apply Finset.sum_congr rfl
    intro l _
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    change j<(l:ℕ)+1 at hj'
    have hln := l.isLt
    have hjn : i+j<n := by have := hfit i hi; omega
    simp [extendWord,observedPrefix,hjn]
  let uInf (w : ℕ → Y) :=
    1+∑ i ∈ G, a*(single (canonicalWeight q d) (fun j : Fin (d+1) => (j:ℕ)+1) r i w-1)
  let vInf (w : ℕ → Y) := 1+∑ i ∈ G, a*(f i w-1)
  have e : (fun w => |u w-v w|) =ᵐ[P] fun w => |vInf w-uInf w| := by
    filter_upwards [eZ] with w hw
    have ee : v w = vInf w := by
      change 1+∑ i ∈ G, a*(max 0 (f i w)-1) = _
      simp only [vInf,max_eq_right (hw _)]
    rw [ee,abs_sub_comm,hU w]
  change (∫ w, |u w-v w| ∂P) ≤ _
  rw [integral_congr_ae e]
  exact physical_cap_stationary_L1 μ r mr hr ir h1 hq hq1 d G ha
end RareAncillaryPadding
