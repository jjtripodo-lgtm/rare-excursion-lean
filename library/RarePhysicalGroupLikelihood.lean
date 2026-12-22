module

public import RareGroupLikelihood
public import RareGroupedIndependence
public import RareActualMarkMass
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory

namespace RareGroupLikelihood
open Set ProbabilityTheory RareRawPathLaw
open scoped ENNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
abbrev Key := ℕ × (Bool × ℕ)

def attemptBank (coin : Key → Ω → Bool) (w : Ω) (j : ℕ) := coin (j,(false,0)) w

noncomputable def lengthIndex (d : ℕ) (coin : Key → Ω → Bool) (w : Ω) (j : ℕ) : Fin (d+1) :=
  ⟨(visitLen (d+1) (by omega) coin w j - 1) % (d+1),Nat.mod_lt _ (by omega)⟩

omit [MeasurableSpace Ω] in
theorem lengthIndex_value (d : ℕ) (coin : Key → Ω → Bool) (w : Ω) (j : ℕ) :
    (lengthIndex d coin w j : ℕ) + 1 = visitLen (d+1) (by omega) coin w j := by
  have h := visitLen_spec (d+1) (by omega) coin w j
  dsimp only at h
  change (visitLen (d+1) (by omega) coin w j - 1) % (d+1) + 1 = _
  rw [Nat.mod_eq_of_lt (by omega : visitLen (d+1) (by omega) coin w j - 1 < d+1)]
  omega

theorem lengthIndex_measurable (d : ℕ) (coin : Key → Ω → Bool)
    (mc : ∀ k, Measurable (coin k)) (j : ℕ) :
    Measurable (fun w => lengthIndex d coin w j) :=
  (measurable_of_countable (fun v : ℕ => (⟨(v-1)%(d+1),Nat.mod_lt _ (by omega)⟩ : Fin (d+1)))).comp
    (visitLen_measurable (d+1) (by omega) coin mc j)

theorem canonical_joint_mark_attempt (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (d : ℕ) (coin : Key → Ω → Bool) (mc : ∀ k, Measurable (coin k))
    (hi : iIndepFun coin ρ) (G : Finset ℕ) :
    ρ.map (fun w => ((fun j : G => lengthIndex d coin w j), attemptBank coin w)) =
      (ρ.map (fun w (j : G) => lengthIndex d coin w j)).prod (ρ.map (attemptBank coin)) := by
  classical
  let J := Bool × ℕ
  let T (j : J) (w : Ω) :=
    if j.1 then visitLen (d+1) (by omega) coin w j.2 else (coin (j.2,(false,0)) w).toNat
  let S := {j : J | j.1 = true}
  let R := {j : J | j.1 = false}
  have hdis : Disjoint S R := by
    rw [Set.disjoint_left]
    intro j hs hr
    exact Bool.noConfusion ((show j.1=true from hs).symm.trans (show j.1=false from hr))
  have mT (i : J) : Measurable (T i) := by
    rcases i with ⟨b,j⟩
    cases b
    · exact (measurable_of_countable Bool.toNat).comp (mc _)
    · exact visitLen_measurable (d+1) (by omega) coin mc j
  have hT : iIndepFun T ρ := marks_attempts_independent ρ (d+1) (by omega) coin mc hi
  let f (x : S → ℕ) (j : G) : Fin (d+1) :=
    ⟨(x ⟨(true,j),rfl⟩ - 1) % (d+1),Nat.mod_lt _ (by omega)⟩
  let g (x : R → ℕ) (j : ℕ) : Bool := decide (x ⟨(false,j),rfl⟩ = 1)
  have mf : Measurable f := Measurable.of_eval (fun j =>
    (measurable_of_countable (fun v : ℕ => (⟨(v-1)%(d+1),Nat.mod_lt _ (by omega)⟩ : Fin (d+1)))).comp
      (measurable_pi_apply (⟨(true,j),rfl⟩ : S)))
  have mg : Measurable g := Measurable.of_eval (fun j =>
    (measurable_of_countable (fun v : ℕ => decide (v=1))).comp
      (measurable_pi_apply (⟨(false,j),rfl⟩ : R)))
  have hI := (hT.indepFun_set S R hdis mT).comp mf mg
  have hm : (f ∘ (fun w (j : S) => T j w)) = (fun w (j : G) => lengthIndex d coin w j) := rfl
  have hA : (g ∘ (fun w (j : R) => T j w)) = attemptBank coin := by
    funext w j
    simp [g,T,attemptBank]
  rw [hm,hA] at hI
  exact hI.map_prod_eq_prod_map_map
    ((Measurable.of_eval (fun j : G => lengthIndex_measurable d coin mc j)).aemeasurable)
    ((Measurable.of_eval (fun j => mc (j,(false,0)))).aemeasurable)

end RareGroupLikelihood

namespace RareGroupLikelihood
open Set ProbabilityTheory RareRawPathLaw
open scoped ENNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

theorem canonical_mark_product (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (d : ℕ) (coin : Key → Ω → Bool) (mc : ∀ k, Measurable (coin k))
    (hi : iIndepFun coin ρ) (q : ℝ) (hq0 : 0≤q)
    (hq : ∀ k j, ρ (coin (k+j,(true,k)) ⁻¹' {true}) = ENNReal.ofReal q)
    (G : Finset ℕ) (p : Fin (d+1) → ℝ)
    (hval : ∀ m : Fin (d+1), p m = q^(m:ℕ) * (if (m:ℕ)=d then 1 else 1-q)) :
    ρ.map (fun w (i : G) => lengthIndex d coin w i) = canonicalMarks p G := by
  classical
  have hk := (marks_attempts_independent ρ (d+1) (by omega) coin mc hi).precomp
    (show Function.Injective (fun i : G => (true,i.val)) from fun _ _ h => Subtype.ext (congrArg Prod.snd h))
  let f (_ : G) (v : ℕ) : Fin (d+1) := ⟨(v-1)%(d+1),Nat.mod_lt _ (by omega)⟩
  have hL : iIndepFun (fun (j : G) w => lengthIndex d coin w j) ρ :=
    hk.comp f (fun _ => measurable_of_countable _)
  rw [hL.map_fun_eq_pi_map (fun i : G => (lengthIndex_measurable d coin mc i).aemeasurable)]
  unfold canonicalMarks
  congr 1
  funext i
  ext S mS
  rw [← Set.biUnion_of_singleton S]
  rw [measure_biUnion,measure_biUnion]
  · apply tsum_congr
    rintro ⟨j,hj⟩
    rw [Measure.map_apply (lengthIndex_measurable d coin mc i) (measurableSet_singleton _),oneMark_single]
    have hE : (fun w => lengthIndex d coin w i) ⁻¹' ({j} : Set (Fin (d+1))) =
        (fun w => visitLen (d+1) (by omega) coin w i) ⁻¹' ({(j:ℕ)+1} : Set ℕ) := by
      ext w
      simp only [mem_preimage,mem_singleton_iff]
      constructor
      · intro h
        rw [← lengthIndex_value d coin w i,h]
      · intro h
        apply Fin.ext
        have hh := lengthIndex_value d coin w i
        omega
    rw [hE, visitLen_mass ρ (d+1) (by omega) coin mc hi _ hq i ((j:ℕ)+1) (by omega) (by have := j.isLt; omega),
      hval]
    have hE' : (j:ℕ)+1=d+1 ↔ (j:ℕ)=d := by omega
    simp only [Nat.add_sub_cancel,hE']
    rw [ENNReal.ofReal_mul (pow_nonneg hq0 _), ENNReal.ofReal_pow hq0]
    congr 1
    split
    · simp
    · rw [ENNReal.ofReal_sub _ hq0,ENNReal.ofReal_one]
  all_goals
    first
    | exact S.to_countable
    | exact fun _ _ => measurableSet_singleton _
    | intro x hx y hy hne; simpa [Set.disjoint_singleton_left] using hne
end RareGroupLikelihood

namespace RareGroupLikelihood
open Set ProbabilityTheory RareRawPathLaw RareMaskDensity RareGroupEnvelope RareAttemptSeparation
open scoped ENNReal BigOperators
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

noncomputable def physicalMask (d : ℕ) (coin : Key → Ω → Bool)
    (G : Finset ℕ) (n : ℕ) (w : Ω) : Fin n → Bool :=
  scheduleFlags (visitLen (d+1) (by omega) coin w) n
    (act G (visitLen (d+1) (by omega) coin w) n (fun j w => attemptBank coin w j) w)

omit [MeasurableSpace Ω] in
theorem physicalMask_eq {d n : ℕ} (coin : Key → Ω → Bool) (G : Finset ℕ) (w : Ω) :
    physicalMask d coin G n w =
      maskFrom G (lengthFrom (fun i : Fin (d+1) => (i:ℕ)+1)) n (fun j (st : ℕ → Bool) => st j)
        ((fun j : G => lengthIndex d coin w j),attemptBank coin w) := by
  classical
  let s (j : ℕ) := if j∈G then attemptBank coin w j else false
  let l := visitLen (d+1) (by omega) coin w
  let k := lengthFrom (fun i : Fin (d+1) => (i:ℕ)+1) (fun j : G => lengthIndex d coin w j)
  have hL (j : ℕ) (hj : j∈G) : l j = k j := by
    simpa [k,l,lengthFrom,hj] using (lengthIndex_value d coin w j).symm
  have hs (j : ℕ) (hh : s j=true) : j∈G := by
    by_contra h
    simp [s,h] at hh
  have hA := RareGroupedIndependence.accepted_congr s s l k n
    (fun _ _ => rfl) (fun j _ hh => hL j (hs j hh))
  change scheduleFlags l n (accepted s l n) = scheduleFlags k n (accepted s k n)
  rw [← hA]
  have hL' (j : ℕ) (hj : j ∈ accepted s l n) : l j=k j :=
    hL j (hs j (accepted_is_earlier_attempt s l j n hj).2)
  funext i
  unfold scheduleFlags
  congr 1
  apply propext
  constructor <;> rintro ⟨j,hj,hji,hil⟩
  · exact ⟨j,hj,hji,by simpa only [hL' j hj] using hil⟩
  · exact ⟨j,hj,hji,by simpa only [hL' j hj]⟩

/-- Physical capped coins, raw emissions, and no reveal of latent labels:
the exact local density is the accepted-component family used by the
Hellinger/linearization estimates. -/
theorem physical_group_component_rn
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0 ≤ r y)
    (h1 : (∫ y, r y ∂μ) = 1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y)) = ν)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (coin : Key → Ω → Bool)
    (mc : ∀ k, Measurable (coin k)) (hi : iIndepFun coin ρ)
    (a q : ℝ) (ha : 0≤a) (ha1 : a≤1) (hq0 : 0≤q)
    (hA : ∀ j, ρ (coin (j,(false,0)) ⁻¹' {true}) = ENNReal.ofReal a)
    (hQ : ∀ k j, ρ (coin (k+j,(true,k)) ⁻¹' {true}) = ENNReal.ofReal q)
    (n d : ℕ) (p : Fin (d+1) → ℝ) (hp : ∀ m, 0≤p m) (hp1 : ∑ m,p m=1)
    (hval : ∀ m : Fin (d+1), p m = q^(m:ℕ) * (if (m:ℕ)=d then 1 else 1-q))
    (G : Finset ℕ) (hG : G ⊆ Finset.range n)
    (hfit : ∀ j ∈ G, j+(d+1) ≤ n) (y₀ : Y) :
    rendered μ ν ρ (physicalMask d coin G n) =
      (Measure.pi (fun _ : Fin n => μ)).withDensity
        (fun y => ENNReal.ofReal (∑ S ∈ G.powerset,
          component p (fun j : Fin (d+1) => (j:ℕ)+1) r a G S (extendWord y₀ n y))) := by
  classical
  let M := Measure.pi (fun _ : Fin n => μ.prod ν)
  let V (w : Ω) : (G → Fin (d+1)) × (ℕ → Bool) :=
    (fun j : G => lengthIndex d coin w j,attemptBank coin w)
  let B := ρ.map (attemptBank coin)
  let len (j : Fin (d+1)) := (j:ℕ)+1
  let st (j : ℕ) (x : ℕ → Bool) := x j
  have mA : Measurable (attemptBank coin) := Measurable.of_eval (fun _ => mc _)
  have mV : Measurable V := (Measurable.of_eval (fun j : G => lengthIndex_measurable d coin mc j)).prodMk mA
  have hV : ρ.map V = (canonicalMarks p G).prod B := by
    rw [show ρ.map V = _ from canonical_joint_mark_attempt ρ d coin mc hi G,
      canonical_mark_product ρ d coin mc hi q hq0 hQ G p hval]
  have hB : IsProbabilityMeasure B := by unfold B; infer_instance
  have Bm (j : ℕ) : Measurable (st j) := measurable_pi_apply j
  have hBC (j : ℕ) : Measurable (fun w => attemptBank coin w j) := mc _
  have hBI : iIndepFun (fun j w => attemptBank coin w j) ρ :=
    hi.precomp (show Function.Injective (fun j : ℕ => (j,(false,0))) from
      fun _ _ h => congrArg Prod.fst h)
  have hBE : B = Measure.infinitePi (fun j => ρ.map (fun w => attemptBank coin w j)) :=
    hBI.map_fun_eq_infinitePi_map hBC
  have hB' : iIndepFun st B := by
    rw [hBE]
    exact iIndepFun_infinitePi (X := fun _ : ℕ => (id : Bool → Bool)) (fun _ => measurable_id)
  have hBA (j : ℕ) : B (st j ⁻¹' {true}) = ENNReal.ofReal a := by
    rw [Measure.map_apply mA ((Bm j) (measurableSet_singleton true))]
    exact hA j
  have hr := one_group_component_rn μ ν r mr ir hr h1 hν B st Bm hB' a ha ha1 hBA p hp hp1 G n hG len
    (fun j hj m => by have hm := m.isLt; simpa [len] using (show j+((m:ℕ)+1) ≤ n by have := hfit j hj; omega)) y₀
  rw [← hr]
  let f (z : ((G → Fin (d+1)) × (ℕ → Bool)) × (Fin n → Y×Y)) :=
    mask (maskFrom G (lengthFrom len) n st z.1) z.2
  have mf : Measurable f := mask_random_measurable _ (maskFrom_measurable G (lengthFrom len) n st Bm)
  change _ = (((canonicalMarks p G).prod B).prod M).map f
  rw [← hV]
  have hh := Measure.map_prod_map ρ M mV (measurable_id (α:=Fin n → Y×Y))
  rw [Measure.map_id] at hh
  rw [hh,Measure.map_map mf (mV.prodMap measurable_id)]
  unfold rendered
  congr 1
  funext z
  exact congrArg (fun b => mask b z.2) (physicalMask_eq coin G z.1)
end RareGroupLikelihood
