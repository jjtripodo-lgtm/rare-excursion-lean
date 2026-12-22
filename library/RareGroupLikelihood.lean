module

public import RareMaskDensity
public import RareGroupEnvelope
public import RareActualSuppressedGroup
public import RareGroupMarginal

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal
namespace RareGroupLikelihood
open RareRawPathLaw RareGroupAccepted RareGroupEnvelope

theorem mask_product {Y : Type*} (r : Y → ℝ) (n : ℕ) (S : Finset ℕ)
    (len : ℕ → ℕ) (w : ℕ → Y)
    (hfit : ∀ j∈S, j+len j ≤ n)
    (hf : ∀ j∈S, openAt S len j) :
    (∏ i : Fin n, _root_.cond (scheduleFlags len n S i) (r (w i)) 1) =
      ∏ i : S, visit r i (len i) w := by
  classical
  let p (i : ℕ) := ∃ j∈S, j ≤ i ∧ i < j+len j
  have hp (i : Fin n) :
      _root_.cond (scheduleFlags len n S i) (r (w i)) 1 =
      if p i then r (w i) else 1 := by
    by_cases h : p i
    · simp [scheduleFlags,p] at h ⊢
    · simp [scheduleFlags,p] at h ⊢
  simp_rw [hp]
  rw [show (∏ i : Fin n, if p i then r (w i) else 1) = _ from
    Fin.prod_univ_eq_prod_range (fun i => if p i then r (w i) else 1) n,
    ← Finset.prod_filter]
  have hprod : (∏ i ∈ S.sigma (fun j => Finset.range (len j)), r (w (i.1+i.2))) =
      ∏ i ∈ (Finset.range n).filter p, r (w i) := by
    refine Finset.prod_bij (fun i _ => i.1+i.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      have hd := Finset.mem_sigma.mp hi
      have hi' := Finset.mem_range.mp hd.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hfit _ hd.1; omega),
        i.1,hd.1,by omega,by omega⟩
    · rintro ⟨j,k⟩ hx ⟨j',k'⟩ hy he
      have hX := Finset.mem_sigma.mp hx
      have hY := Finset.mem_sigma.mp hy
      have hK := Finset.mem_range.mp hX.2
      have hK' := Finset.mem_range.mp hY.2
      dsimp only at he hK hK' hX hY
      have hj : j = j' := by
        rcases lt_trichotomy j j' with hh | hh | hh
        · have hh' := hf j' hY.1 j hX.1 hh
          omega
        · exact hh
        · have hh' := hf j hX.1 j' hY.1 hh
          omega
      subst j'
      have hk : k=k' := by omega
      subst k'
      rfl
    · intro i hi
      obtain ⟨j,hj,hji,hil⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨⟨j,i-j⟩,Finset.mem_sigma.mpr ⟨hj,Finset.mem_range.mpr (by change i-j < len j; omega)⟩,by change j+(i-j)=i; omega⟩
  rw [← hprod,Finset.prod_sigma]
  exact Finset.prod_subtype S (fun _ => Iff.rfl) (fun i => visit r i (len i) w)
end RareGroupLikelihood

namespace RareGroupLikelihood
open Set ProbabilityTheory RareRawPathLaw RareAttemptSeparation RareGroupDensity RareMaskDensity
open scoped ENNReal BigOperators

variable {Y Ω Γ : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [MeasurableSpace Γ]
  [Fintype Γ] [DiscreteMeasurableSpace Γ]

noncomputable def act (G : Finset ℕ) (len : ℕ → ℕ) (n : ℕ) (st : ℕ → Ω → Bool) (w : Ω) :=
  accepted (fun j => if j ∈ G then st j w else false) len n

theorem act_measurable (G : Finset ℕ) (len : ℕ → ℕ) (n : ℕ) (st : ℕ → Ω → Bool)
    (ms : ∀ j, Measurable (st j)) :
    Measurable (act G len n st) := by
  classical
  let ss (j : ℕ) (w : Ω) := if j ∈ G then st j w else false
  have h : ∀ w, grouped (fun j => ss j w) len (fun _ => ()) n = act G len n st w := by
    intro w
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold act at *
      rw [grouped,accepted,ih]
      simp [ss]
  let X (w : Ω) := grouped (fun j => ss j w) len (fun _ => ()) n
  have hm : Measurable X := grouped_measurable ss (fun j _ => len j) (fun _ => ())
    (fun j => by
      by_cases hj : j ∈ G
      · simpa only [ss, ite_eq_left hj] using ms j
      · simpa only [ss, ite_eq_right hj] using (measurable_const (a:=false))) (fun _ => measurable_const) n
  convert hm using 1
  funext w
  exact (h w).symm

noncomputable def maskFrom (G : Finset ℕ) (len : Γ → ℕ → ℕ) (n : ℕ)
    (st : ℕ → Ω → Bool) (z : Γ × Ω) : Fin n → Bool :=
  scheduleFlags (len z.1) n (act G (len z.1) n st z.2)

theorem maskFrom_measurable (G : Finset ℕ) (len : Γ → ℕ → ℕ) (n : ℕ)
    (st : ℕ → Ω → Bool) (ms : ∀ j, Measurable (st j)) (i : Fin n) :
    Measurable (fun z => maskFrom G len n st z i) := by
  apply measurable_from_prod_countable_right
  intro m
  exact (measurable_of_countable (fun A : Finset ℕ => scheduleFlags (len m) n A i)).comp
    (act_measurable G (len m) n st ms)

noncomputable def quotedDensity (r : Y → ℝ) (a : ℝ≥0∞) (G : Finset ℕ) (n : ℕ)
    (l : Γ → ℕ → ℕ) (mark : Γ → ℝ≥0∞) (y : Fin n → Y) : ℝ≥0∞ :=
  ∑ S ∈ G.powerset, ∑ m, mark m * weight a G S (l m) *
    ENNReal.ofReal (maskDensity r (scheduleFlags (l m) n S) y)

/-- Exact raw density on the full finite coordinate word. The latent attempt
and mark banks are independently sampled, then both integrated out. -/
theorem one_group_rn (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0 ≤ r y)
    (h1 : (∫ y, r y ∂μ) = 1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y)) = ν)
    (κ : Measure Γ) [IsProbabilityMeasure κ] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (st : ℕ → Ω → Bool) (ms : ∀ j, Measurable (st j)) (hi : iIndepFun st ρ)
    (a : ℝ≥0∞) (ha : ∀ j, ρ (st j ⁻¹' {true}) = a)
    (G : Finset ℕ) (n : ℕ) (hG : G ⊆ Finset.range n) (l : Γ → ℕ → ℕ) :
    rendered μ ν (κ.prod ρ) (maskFrom G l n st) =
      (Measure.pi (fun _ : Fin n => μ)).withDensity
        (quotedDensity r a G n l (fun m => κ {m})) := by
  classical
  let M := Measure.pi (fun _ : Fin n => μ.prod ν)
  let N := Measure.pi (fun _ : Fin n => μ)
  let D (m : Γ) (A : Finset ℕ) := fun y =>
    ENNReal.ofReal (maskDensity r (scheduleFlags (l m) n A) y)
  have mD (m : Γ) (A : Finset ℕ) : Measurable (D m A) :=
    ENNReal.measurable_ofReal.comp (maskDensity_measurable r mr _)
  ext S hS
  let F (m : Γ) (A : Finset ℕ) := ∫⁻ y in S, D m A y ∂N
  have eqF (m : Γ) (A : Finset ℕ) :
      M ((mask (scheduleFlags (l m) n A)) ⁻¹' S) = F m A := by
    have hh := congrArg (fun η : Measure (Fin n → Y) => η S)
      (masked_tape_density μ ν r ir hr h1 hν (scheduleFlags (l m) n A))
    rw [Measure.map_apply (mask_measurable _) hS,withDensity_apply _ hS] at hh
    exact hh
  let R (x : (Γ × Ω) × (Fin n → Y×Y)) := mask (maskFrom G l n st x.1) x.2
  have mR : Measurable R := mask_random_measurable _ (maskFrom_measurable G l n st ms)
  change (((κ.prod ρ).prod M).map R) S = _
  rw [Measure.map_apply mR hS,Measure.prod_apply (hS.preimage mR),
    lintegral_prod _ (measurable_measure_prodMk_left (hS.preimage mR)).aemeasurable]
  change (∫⁻ m, ∫⁻ w, M ((mask (scheduleFlags (l m) n (act G (l m) n st w))) ⁻¹' S) ∂ρ ∂κ) = _
  simp_rw [eqF]
  rw [lintegral_fintype]
  simp_rw [mul_comm _ (κ {_})]
  have hh := finite_marked_density ρ st ms hi a ha l hG (fun m => κ {m}) F
  change (∑ m, κ {m} * (∫⁻ w, F m (act G (l m) n st w) ∂ρ)) = _
  rw [show (∑ m, κ {m} * (∫⁻ w, F m (act G (l m) n st w) ∂ρ)) = _ from hh,
    withDensity_apply _ hS]
  change _ = ∫⁻ y in S, ∑ A ∈ G.powerset, ∑ m, κ {m} * weight a G A (l m) * D m A y ∂N
  have hD (A : Finset ℕ) (m : Γ) :
      Measurable (fun y => κ {m} * weight a G A (l m) * D m A y) :=
    Measurable.mul measurable_const (mD m A)
  have hOuter (A : Finset ℕ) : Measurable (fun y =>
      ∑ m, κ {m} * weight a G A (l m) * D m A y) :=
    Finset.measurable_sum _ (fun m _ => hD A m)
  rw [lintegral_finsetSum _ (fun A _ => hOuter A)]
  apply Finset.sum_congr rfl
  intro A _
  rw [lintegral_finsetSum _ (fun m _ => hD A m)]
  apply Finset.sum_congr rfl
  intro m _
  unfold F
  rw [lintegral_const_mul _ (mD m A)]
end RareGroupLikelihood

namespace RareGroupLikelihood
open RareGroupAccepted RareGroupEnvelope RareMaskDensity RareGroupDensity
open scoped ENNReal BigOperators

theorem weight_congr {G S : Finset ℕ} (a : ℝ≥0∞) {l l' : ℕ → ℕ}
    (h : ∀ j∈S, l j = l' j) :
    weight a G S l = weight a G S l' := by
  classical
  have hO (i : ℕ) : openAt S l i ↔ openAt S l' i := by
    constructor <;> intro hs j hj hji <;> simpa only [h j hj] using hs j hj hji
  have hF : free G S l = free G S l' := by
    ext i
    simp only [free, Finset.mem_filter, hO]
  unfold weight
  simp only [hO,hF]

theorem restrict_full_product {Y L : Type*} [Fintype L] (p : L → ℝ) (hp : ∀ m, 0≤p m)
    (hp1 : ∑ m, p m = 1)
    (len : L → ℕ) (r : Y → ℝ) (hr : ∀ y, 0 ≤ r y)
    (a : ℝ) (ha : 0≤a) (ha1 : a≤1) (G S : Finset ℕ)
    (hS : S ⊆ G) (n : ℕ) (hfit : ∀ j∈G, ∀ m, j+len m ≤ n) (w : ℕ → Y) :
    (∑ m : G → L, (∏ i : G, ENNReal.ofReal (p (m i))) *
      weight (ENNReal.ofReal a) G S (lengthFrom len m) *
      ENNReal.ofReal (maskDensity r (RareRawPathLaw.scheduleFlags (lengthFrom len m) n S)
        (fun i => w i))) = ENNReal.ofReal (component p len r a G S w) := by
  classical
  let P (i : G) := i.val ∈ S
  let e : Subtype P ≃ S :=
    ⟨fun i => ⟨i.1.1,i.2⟩, fun i => ⟨⟨i.1,hS i.2⟩,i.2⟩, fun _ => rfl, fun _ => rfl⟩
  let F (f : S → L) := weight (ENNReal.ofReal a) G S (lengthFrom len f) *
    ENNReal.ofReal (∏ i : S, visit r i (len (f i)) w)
  have hm (m : G → L) (j : ℕ) (hj : j∈S) :
      lengthFrom len m j = lengthFrom len (fun i : S => m ⟨i.1,hS i.2⟩) j := by
    simp [lengthFrom,hj,hS hj]
  have hF (m : G → L) :
      weight (ENNReal.ofReal a) G S (lengthFrom len m) *
        ENNReal.ofReal (maskDensity r (RareRawPathLaw.scheduleFlags (lengthFrom len m) n S)
          (fun i => w i)) =
      F (fun i : S => m ⟨i.1,hS i.2⟩) := by
    unfold F
    rw [← weight_congr (ENNReal.ofReal a) (hm m)]
    by_cases hf : ∀ j∈S, openAt S (lengthFrom len m) j
    · have hl (j : ℕ) (hj : j∈S) : j+lengthFrom len m j ≤ n := by
        simpa [lengthFrom,hS hj] using hfit j (hS hj) (m ⟨j,hS hj⟩)
      rw [show maskDensity r (RareRawPathLaw.scheduleFlags (lengthFrom len m) n S)
            (fun i => w i) = _ from mask_product r n S (lengthFrom len m) w hl hf]
      congr 2
      apply Finset.prod_congr rfl
      intro i _
      simp [lengthFrom,hS i.2]
    · simp [weight,hf]
  simp only [mul_assoc,hF]
  have eR (m : G → L) : (fun i : S => m ⟨i.1,hS i.2⟩) = (fun i : Subtype P => m i.1) ∘ e.symm := rfl
  simp only [eR]
  rw [RareGroupMarginal.restrict_marks (fun (_ : G) m => ENNReal.ofReal (p m))
    (fun _ => by rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => hp m),hp1,ENNReal.ofReal_one]) P
      (fun f => F (f ∘ e.symm))]
  let E : (Subtype P → L) ≃ (S → L) := e.arrowCongr (Equiv.refl L)
  rw [← E.symm.sum_comp]
  have hprob (f : S → L) : (∏ i : Subtype P, ENNReal.ofReal (p (E.symm f i))) =
      ∏ i : S, ENNReal.ofReal (p (f i)) := by
    change (∏ i : Subtype P, ENNReal.ofReal (p (f (e i)))) = _
    exact e.prod_comp (fun i : S => ENNReal.ofReal (p (f i)))
  have hE (f : S → L) : E.symm f ∘ e.symm = f := by
    funext i
    change f (e (e.symm i)) = f i
    rw [e.apply_symm_apply]
  simp only [hprob,hE]
  unfold component
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro f _
    unfold F weight
    split
    next hf =>
      have ah : ENNReal.ofReal (1-a) = 1-ENNReal.ofReal a := by
        rw [ENNReal.ofReal_sub _ ha, ENNReal.ofReal_one]
      have hv (i : S) : 0 ≤ visit r i (len (f i)) w :=
        Finset.prod_nonneg (fun _ _ => hr _)
      have hn : 0 ≤ 1-a := sub_nonneg.mpr ha1
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow ha, ENNReal.ofReal_pow hn, ah,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (hp _) (hv i))]
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hv i)]
      simp_rw [ENNReal.ofReal_mul (hp _), Finset.prod_mul_distrib]
      ac_rfl
    next hf => simp
  · intro f _
    split
    next =>
      exact mul_nonneg
        (mul_nonneg (pow_nonneg ha _) (pow_nonneg (sub_nonneg.mpr ha1) _))
        (Finset.prod_nonneg (fun i _ => mul_nonneg (hp _) (Finset.prod_nonneg (fun _ _ => hr _))))
    next => exact le_rfl
end RareGroupLikelihood

namespace RareGroupLikelihood
open Set ProbabilityTheory RareRawPathLaw RareAttemptSeparation RareGroupDensity RareMaskDensity
  RareGroupEnvelope
open scoped ENNReal BigOperators

variable {Y Ω L : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [Fintype L]
  [MeasurableSpace L] [DiscreteMeasurableSpace L]

noncomputable def oneMark (p : L → ℝ) : Measure L :=
  ∑ m, ENNReal.ofReal (p m) • Measure.dirac m

theorem oneMark_single (p : L → ℝ) (j : L) : oneMark p {j} = ENNReal.ofReal (p j) := by
  classical
  simp only [oneMark, sum_apply,MeasurableSet.singleton,smul_apply,
    Measure.dirac_apply',smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ h; simp [Set.indicator_of_notMem (show b ∉ ({j}:Set L) from h)]
  · simp
  
omit [DiscreteMeasurableSpace L] in
theorem oneMark_probability (p : L → ℝ) (hp : ∀ m, 0≤p m) (hp1 : ∑ m,p m=1) :
    IsProbabilityMeasure (oneMark p) := by
  constructor
  rw [show oneMark p Set.univ = ∑ j, ENNReal.ofReal (p j) from by
    simp [oneMark]]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hp j),hp1,ENNReal.ofReal_one]

noncomputable def canonicalMarks (p : L → ℝ) (G : Finset ℕ) : Measure (G → L) :=
  Measure.pi (fun _ : G => oneMark p)

theorem canonicalMarks_single (p : L → ℝ) (hp : ∀ m, 0≤p m) (hp1 : ∑ m,p m=1)
    (G : Finset ℕ) (f : G → L) :
    canonicalMarks p G {f} = ∏ i : G, ENNReal.ofReal (p (f i)) := by
  let h := oneMark_probability p hp hp1
  rw [canonicalMarks, Measure.pi_singleton]
  simp_rw [oneMark_single]

noncomputable def extendWord (y₀ : Y) (n : ℕ) (y : Fin n → Y) (j : ℕ) :=
  if hj : j<n then y ⟨j,hj⟩ else y₀

/-- The weighted accepted-component formula used in the one-group
linearization is the actual unlabelled, independently marked observation
law, not a separately posited likelihood. -/
theorem one_group_component_rn (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0 ≤ r y)
    (h1 : (∫ y, r y ∂μ) = 1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y)) = ν)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (st : ℕ → Ω → Bool) (ms : ∀ j, Measurable (st j)) (hi : iIndepFun st ρ)
    (a : ℝ) (ha : 0≤a) (ha1 : a≤1) (hA : ∀ j, ρ (st j ⁻¹' {true}) = ENNReal.ofReal a)
    (p : L → ℝ) (hp : ∀ m, 0≤p m) (hp1 : ∑ m,p m=1)
    (G : Finset ℕ) (n : ℕ) (hG : G ⊆ Finset.range n)
    (len : L → ℕ) (hfit : ∀ j∈G, ∀ m, j+len m ≤ n) (y₀ : Y) :
    rendered μ ν ((canonicalMarks p G).prod ρ) (maskFrom G (lengthFrom len) n st) =
      (Measure.pi (fun _ : Fin n => μ)).withDensity
        (fun y => ENNReal.ofReal (∑ S ∈ G.powerset, component p len r a G S (extendWord y₀ n y))) := by
  classical
  let h := oneMark_probability p hp hp1
  let hκ : IsProbabilityMeasure (canonicalMarks p G) := by unfold canonicalMarks; infer_instance
  rw [one_group_rn μ ν r mr ir hr h1 hν (canonicalMarks p G) ρ st ms hi _ hA G n hG (lengthFrom len)]
  congr 1
  funext y
  unfold quotedDensity
  rw [ENNReal.ofReal_sum_of_nonneg (fun S _ =>
    (component_le p hp len r hr ha ha1 G S n (fun j hj => hG ((Finset.mem_powerset.mp ‹S ∈ G.powerset›) hj))
      (extendWord y₀ n y)).1)]
  apply Finset.sum_congr rfl
  intro S hS
  have H := restrict_full_product p hp hp1 len r hr a ha ha1 G S (Finset.mem_powerset.mp hS)
    n hfit (extendWord y₀ n y)
  have he : (fun i : Fin n => extendWord y₀ n y i) = y := by
    funext i
    simp [extendWord,i.isLt]
  simpa only [canonicalMarks_single p hp hp1,he] using H
end RareGroupLikelihood
