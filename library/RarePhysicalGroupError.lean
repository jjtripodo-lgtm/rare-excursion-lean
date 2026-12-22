module

public import RarePhysicalGroupLikelihood
public import RareGroupClose
public import RareGroupCapNorm

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace RareGroupLikelihood
open RareGroupEnvelope RareActualCappedVisit

variable {Y : Type*} [MeasurableSpace Y]

private def wordPrefix (n : ℕ) (w : ℕ → Y) : Fin n → Y := fun i => w i

private theorem prefix_preserving (μ : Measure Y) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (wordPrefix n) (Measure.infinitePi (fun _ : ℕ => μ))
      (Measure.pi (fun _ : Fin n => μ)) := by
  let e : (Finset.range n : Finset ℕ) ≃ Fin n :=
    ⟨fun i => ⟨i,Finset.mem_range.mp i.property⟩,
      fun i => ⟨i,Finset.mem_range.mpr i.isLt⟩, fun _ => rfl,fun _ => rfl⟩
  have h₁ : MeasurePreserving (Finset.range n).restrict
      (Measure.infinitePi (fun _ : ℕ => μ))
      (Measure.pi (fun _ : (Finset.range n : Finset ℕ) => μ)) :=
    ⟨Measurable.of_eval (fun i => measurable_pi_apply (i : ℕ)),Measure.infinitePi_map_restrict _⟩
  have h₂ := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => μ) e
  exact h₂.comp h₁

omit [MeasurableSpace Y] in
private theorem visit_local (r : Y → ℝ) (n i l : ℕ) (h : i+l ≤ n)
    (y₀ : Y) (w : ℕ → Y) :
    visit r i l (extendWord y₀ n (wordPrefix n w)) = visit r i l w := by
  apply Finset.prod_congr rfl
  intro j hj
  have ij : i+j < n := by have := Finset.mem_range.mp hj; omega
  simp [extendWord,wordPrefix,ij]

omit [MeasurableSpace Y] in
private theorem single_local {L : Type*} [Fintype L] (p : L → ℝ) (len : L → ℕ)
    (r : Y → ℝ) (n i : ℕ) (h : ∀ l, i+len l ≤ n) (y₀ : Y) (w : ℕ → Y) :
    single p len r i (extendWord y₀ n (wordPrefix n w)) = single p len r i w := by
  apply Finset.sum_congr rfl
  intro l _
  rw [visit_local r n i (len l) (h l)]

omit [MeasurableSpace Y] in
private theorem component_local {L : Type*} [Fintype L] (p : L → ℝ) (len : L → ℕ)
    (r : Y → ℝ) (a : ℝ) (n : ℕ) (G S : Finset ℕ) (h : ∀ i ∈ S, ∀ l, i+len l ≤ n)
    (y₀ : Y) (w : ℕ → Y) :
    component p len r a G S (extendWord y₀ n (wordPrefix n w)) =
      component p len r a G S w := by
  classical
  unfold component
  apply Finset.sum_congr rfl
  intro f _
  split
  · congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [visit_local r n i (len (f i)) (h i i.property (f i))]
  · rfl

/-- The canonical capped geometric block's density minus its linearized score, on the
literal finite null word. The norm bound is uniform in the duration cutoff. -/
theorem physical_group_density_error
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (mr : Measurable r)
    (hr : ∀ y, 0 ≤ r y) {a q R : ℝ} (ha : 0≤a) (ha1 : a≤1)
    (hq : 0<q) (hq1 : q<1) (hR : 0≤R) (hqr : q*R<1)
    {b : ℝ≥0∞} (hb : 1≤b) (hbf : b≠∞) (hrn : eLpNorm r b μ ≤ ENNReal.ofReal R)
    (n d : ℕ) (G : Finset ℕ) (hG : G ⊆ Finset.range n)
    (hfit : ∀ j∈G, j+(d+1) ≤ n) (y₀ : Y)
    (hsmall : (G.card : ℝ)*(a*(R+((1-q)*R)/(1-q*R))) ≤ 1/2) :
    let K := R+((1-q)*R)/(1-q*R)
    let p := canonicalWeight q d
    let len := fun l : Fin (d+1) => (l:ℕ)+1
    eLpNorm (fun y : Fin n → Y =>
      (∑ S ∈ G.powerset, component p len r a G S (extendWord y₀ n y)) -
      (1+∑ i ∈ G, a*(single p len r i (extendWord y₀ n y)-1))) b
      (Measure.pi (fun _ : Fin n => μ)) ≤
      ENNReal.ofReal ((1/2+K+2*K^2)*((G.card:ℝ)*a)^2) := by
  classical
  dsimp only
  let K := R+((1-q)*R)/(1-q*R)
  let p := canonicalWeight q d
  let len := fun l : Fin (d+1) => (l:ℕ)+1
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let Z (j : ℕ) (w : ℕ → Y) := w j
  have mZ : ∀ j, Measurable (Z j) := fun j => measurable_pi_apply j
  have iZ : iIndepFun Z P := iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ => measurable_id)
  have hp : ∀ l, 0 ≤ p l := canonicalWeight_nonneg hq.le hq1.le d
  have hK : 0≤K := add_nonneg hR (div_nonneg (mul_nonneg (by linarith) hR) (by linarith))
  have hEnd : ∀ i∈G, ∀ l : Fin (d+1), i+len l ≤ n := by
    intro i hi l
    exact (Nat.add_le_add_left l.isLt i).trans (hfit i hi)
  have hnorm (j : ℕ) : eLpNorm (fun w => r (Z j w)) b P ≤ ENNReal.ofReal R := by
    change eLpNorm (r ∘ Z j) b P ≤ _
    rw [eLpNorm_comp_measurePreserving mr.aestronglyMeasurable
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j)]
    exact hrn
  have hpLp (i : ℕ) : eLpNorm (fun w => single p len r i (fun j => Z j w)) b P ≤
      ENNReal.ofReal K := by
    simp_rw [show ∀ w : ℕ → Y, single p len r i (fun j => Z j w) =
      cap (fun j v => q*r (Z j v)) ((1-q)/q) (d+1) i w from
        fun w => canonical_single r q hq.ne' d i w]
    exact cap_uniform_eLpNorm P (fun j w => r (Z j w))
      (fun j => mr.comp (mZ j)) (iZ.comp (fun _ => r) (fun _ => mr))
      hb hbf hq hq1 hR hqr hnorm d i
  have H := RareGroupClose.group_linearization P Z mZ iZ p hp len r mr hr ha ha1 hK G n hG hEnd
    hb hbf hsmall (fun i _ => hpLp i)
  let E (y : Fin n → Y) := (∑ S ∈ G.powerset, component p len r a G S (extendWord y₀ n y)) -
    (1+∑ i ∈ G, a*(single p len r i (extendWord y₀ n y)-1))
  have mE : Measurable E := by
    have mExt : Measurable (extendWord y₀ n) := Measurable.of_eval fun k => by
      by_cases hk : k<n
      · simpa [extendWord,hk] using (measurable_pi_apply (⟨k,hk⟩ : Fin n) :
          Measurable (fun y : Fin n → Y => y ⟨k,hk⟩))
      · simp [extendWord,hk,measurable_const]
    have ms (i : ℕ) : Measurable (single p len r i) := by
      unfold single visit
      exact Finset.measurable_sum _ fun l _ => measurable_const.mul
        (Finset.measurable_prod (Finset.range (len l)) fun j _ => mr.comp (measurable_pi_apply _))
    exact (Finset.measurable_sum _ fun S _ => (RareGroupComponentLp.measurable_component _ _ _ mr _ _ _).comp mExt).sub
      (measurable_const.add (Finset.measurable_sum _ fun i _ =>
        measurable_const.mul (((ms i).comp mExt).sub measurable_const)))
  change eLpNorm E b _ ≤ ENNReal.ofReal ((1/2+K+2*K^2)*((G.card:ℝ)*a)^2)
  rw [← eLpNorm_comp_measurePreserving mE.aestronglyMeasurable (prefix_preserving μ n)]

  let F (w : ℕ → Y) := (∑ S ∈ G.powerset, component p len r a G S w) -
    (1+∑ i ∈ G, a*(single p len r i w-1))
  have hF : eLpNorm F b P ≤ ENNReal.ofReal ((1/2+K+2*K^2)*((G.card:ℝ)*a)^2) := by
    have he : F = (∑ S ∈ G.powerset, fun w => component p len r a G S (fun j => Z j w)) -
        ((fun _ => 1) + ∑ i ∈ G, fun w => a*(single p len r i (fun j => Z j w)-1)) := by
      funext w
      simp only [F,Z,Pi.sub_apply,Pi.add_apply,Finset.sum_apply]
    rw [he]
    exact H
  have eq : E ∘ wordPrefix n = F := by
    funext w
    change (∑ S ∈ G.powerset, component p len r a G S (extendWord y₀ n (wordPrefix n w))) -
      (1+∑ i ∈ G, a*(single p len r i (extendWord y₀ n (wordPrefix n w))-1)) = F w
    have e1 : (∑ S ∈ G.powerset, component p len r a G S (extendWord y₀ n (wordPrefix n w))) =
        ∑ S ∈ G.powerset, component p len r a G S w :=
      Finset.sum_congr rfl (fun S hS => component_local p len r a n G S
        (fun i hi => hEnd i ((Finset.mem_powerset.mp hS) hi)) y₀ w)
    have e2 : (∑ i ∈ G, a*(single p len r i (extendWord y₀ n (wordPrefix n w))-1)) =
        ∑ i ∈ G, a*(single p len r i w-1) :=
      Finset.sum_congr rfl (fun i hi => by rw [single_local p len r n i (hEnd i hi)])
    rw [e1,e2]
  exact eq.symm ▸ hF
end RareGroupLikelihood
