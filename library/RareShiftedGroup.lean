module

public import RareSpatialFamilyProduct

@[expose] public section

namespace RareShiftedGroup
open MeasureTheory ProbabilityTheory Set
open RareRawPathLaw RareAttemptSeparation RareGroupLikelihood RareGroupedIndependence RareMaskDensity

def shiftKey (off : ℕ) (k : Key) : Key :=
  (off+k.1,(k.2.1,if k.2.1 then off+k.2.2 else k.2.2))

theorem shiftKey_injective (off : ℕ) : Function.Injective (shiftKey off) := by
  rintro ⟨t,b,j⟩ ⟨t',b',j'⟩ he
  have hb : b=b' := congrArg (fun p : Key => p.2.1) he
  subst b'
  have ht : t=t' := Nat.add_left_cancel (congrArg Prod.fst he)
  subst t'
  have hj := congrArg (fun p : Key => p.2.2) he
  cases b
  · change j=j' at hj
    subst j'
    rfl
  · change off+j=off+j' at hj
    have e : j=j' := Nat.add_left_cancel hj
    subst j'
    rfl

theorem shift_mark {Ω : Type*} (off d : ℕ) (coin : Key → Ω → Bool) (w : Ω) (j : ℕ) :
    visitLen (d+1) (by omega) (coin ∘ shiftKey off) w j =
      visitLen (d+1) (by omega) coin w (off+j) := by
  unfold visitLen
  apply Nat.find_congr'
  intro k
  simp [shiftKey,Nat.add_assoc]

def offEmb (off : ℕ) : ℕ ↪ ℕ := ⟨(off+·),fun _ _ h => Nat.add_left_cancel h⟩

theorem accepted_shift (off : ℕ) (st : ℕ → Bool) (len : ℕ → ℕ)
    (h0 : ∀ j<off, st j=false) (n : ℕ) :
    accepted st len (off+n) =
      (accepted (fun j => st (off+j)) (fun j => len (off+j)) n).map (offEmb off) := by
  classical
  induction n with
  | zero =>
    simp only [Nat.add_zero,accepted,Finset.map_empty]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have he := accepted_is_earlier_attempt st len j off hj
    rw [h0 j he.1] at he
    exact Bool.noConfusion he.2
  | succ n ih =>
    have hC : (st (off+n) = true ∧ ∀ j ∈ accepted st len (off+n), j+len j < off+n) ↔
        (st (off+n) = true ∧
          ∀ j ∈ accepted (fun j => st (off+j)) (fun j => len (off+j)) n, j+len (off+j) < n) := by
      rw [ih]
      constructor
      · rintro ⟨he,hh⟩
        refine ⟨he,fun j hj => ?_⟩
        have hk := hh (offEmb off j) (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
        change (off+j)+len (off+j)<off+n at hk
        omega
      · rintro ⟨he,hh⟩
        refine ⟨he,?_⟩
        rintro j hj
        obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
        have h := hh k hk
        change off+k+len (off+k)<off+n
        omega
    rw [show off+(n+1)=(off+n)+1 by omega,accepted,accepted]
    split
    next h =>
      simp only [ite_eq_left (hC.mp h), Finset.map_insert, ih]
      rfl
    next h => simp only [ite_eq_right (fun e => h (hC.mpr e)),ih]

/-- Shift an actual physical group window to time zero without changing
which underlying coins are used. The physical observation index is not
shifted relative to the chosen attempt-origin index. -/
theorem physical_mask_shift {Ω : Type*} (d off n N : ℕ) (hn : off+n≤N)
    (coin : Key → Ω → Bool) (A : Finset ℕ) (w : Ω) (i : Fin n) :
    physicalMask d coin (A.map (offEmb off)) N w ⟨off+i,by have := i.isLt; omega⟩ =
      physicalMask d (coin ∘ shiftKey off) A n w i := by
  classical
  let st (j : ℕ) := if j ∈ A.map (offEmb off) then attemptBank coin w j else false
  let len := visitLen (d+1) (by omega) coin w
  let st' (j : ℕ) := if j∈A then attemptBank (coin ∘ shiftKey off) w j else false
  let len' := visitLen (d+1) (by omega) (coin ∘ shiftKey off) w
  have h0 (j : ℕ) (hj : j<off) : st j=false := by
    have hJ : j ∉ A.map (offEmb off) := by
      intro hz
      obtain ⟨k,_,he⟩ := Finset.mem_map.mp hz
      change off+k=j at he
      omega
    simp only [st,ite_eq_right hJ]
  have hs : (fun j => st (off+j)) = st' := by
    funext j
    have hA : off+j ∈ A.map (offEmb off) ↔ j∈A := by
      change offEmb off j ∈ A.map (offEmb off) ↔ j∈A
      simp only [Finset.mem_map,Function.Embedding.apply_eq_iff_eq,exists_eq_right]
    simp only [st,st',hA,attemptBank,shiftKey,Function.comp_apply]
    rfl
  have hl : (fun j => len (off+j)) = len' := funext (fun j => (shift_mark off d coin w j).symm)
  have hA := accepted_shift off st len h0 n
  rw [hs,hl] at hA
  change scheduleFlags len N (accepted st len N) _ = scheduleFlags len' n (accepted st' len' n) i
  unfold scheduleFlags
  congr 1
  apply propext
  constructor
  · rintro ⟨j,hj,hji,hij⟩
    change j ≤ off+i.val at hji
    change off+i.val < j+len j at hij
    have hJ : j<off+n := by have := i.isLt; omega
    have hj' := accepted_prefix_mem hJ hn hj
    rw [hA] at hj'
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj'
    change off+k≤off+i.val at hji
    change off+i.val<off+k+len (off+k) at hij
    rw [show len (off+k)=len' k from congrFun hl k] at hij
    exact ⟨k,hk,by omega,by omega⟩
  · rintro ⟨k,hk,hki,hik⟩
    have hk' : off+k ∈ accepted st len (off+n) := by
      rw [hA]
      exact Finset.mem_map.mpr ⟨k,hk,rfl⟩
    refine ⟨off+k,accepted_le hn hk',?_ ,?_⟩
    · change off+k≤off+i.val; omega
    · change off+i.val<off+k+len (off+k)
      have he := congrFun hl k
      rw [he]
      omega
end RareShiftedGroup

namespace RareShiftedGroup
open MeasureTheory ProbabilityTheory Set
open RareMaskDensity RareGroupLikelihood
open scoped ENNReal BigOperators

theorem pi_inj_project {J K Y : Type*} [Fintype J] [Fintype K] [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (e : J → K) (he : Function.Injective e) :
    (Measure.pi (fun _ : K => μ)).map (fun x i => x (e i)) = Measure.pi (fun _ : J => μ) := by
  classical
  have h := iIndepFun_pi (μ:=fun _ : K => μ) (X:=fun _ => (id : Y → Y)) (fun _ => aemeasurable_id)
  have h' := (h.precomp he).map_fun_eq_pi_map (fun i => (measurable_pi_apply (e i)).aemeasurable)
  rw [h']
  congr 1
  funext i
  change (Measure.pi (fun _ : K => μ)).map (Function.eval (e i)) = μ
  rw [Measure.pi_map_eval]
  simp

/-- Exact local record law after selecting and renumbering a contiguous
window of the physical render. Only same-model coin-address offsets are
used; no iid assertion about observation words is assumed. -/
theorem shifted_group_law {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (d off n N : ℕ) (hn : off+n≤N)
    (coin : Key → Ω → Bool) (mc : ∀ k, Measurable (coin k)) (A : Finset ℕ) :
    let select (i : Fin n) : Fin N := ⟨off+i,by have := i.isLt; omega⟩
    (rendered μ ν ρ (physicalMask d coin (A.map (offEmb off)) N)).map
      (fun (y : Fin N → Y) i => y (select i)) =
      rendered μ ν ρ (physicalMask d (coin ∘ shiftKey off) A n) := by
  let select (i : Fin n) : Fin N := ⟨off+i,by have := i.isLt; omega⟩
  have hse : Function.Injective select := by
    intro i j e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  let m := physicalMask d coin (A.map (offEmb off)) N
  let m' := physicalMask d (coin ∘ shiftKey off) A n
  let M := Measure.pi (fun _ : Fin N => μ.prod ν)
  let M' := Measure.pi (fun _ : Fin n => μ.prod ν)
  let r (z : Ω × (Fin N → Y×Y)) := mask (m z.1) z.2
  let r' (z : Ω × (Fin n → Y×Y)) := mask (m' z.1) z.2
  let P (w : Fin N → Y×Y) (i : Fin n) := w (select i)
  let Q (w : Fin N → Y) (i : Fin n) := w (select i)
  have mP : Measurable P := Measurable.of_eval (fun i => measurable_pi_apply (select i))
  have mQ : Measurable Q := Measurable.of_eval (fun i => measurable_pi_apply (select i))
  have mm := RareGroupedSource.physicalMask_measurable d coin mc (A.map (offEmb off)) N
  have mm' := RareGroupedSource.physicalMask_measurable d (coin ∘ shiftKey off) (fun k => mc _) A n
  have mr : Measurable r := mask_random_measurable m (fun i => (measurable_pi_apply i).comp mm)
  have mr' : Measurable r' := mask_random_measurable m' (fun i => (measurable_pi_apply i).comp mm')
  have hP : M.map P = M' := pi_inj_project (μ.prod ν) select hse
  have h := Measure.map_prod_map ρ M measurable_id mP
  rw [Measure.map_id,hP] at h
  change ((ρ.prod M).map r).map Q = (ρ.prod M').map r'
  rw [h,Measure.map_map mQ mr,Measure.map_map mr' (measurable_id.prodMap mP)]
  congr 1
  funext z i
  change letter (m z.1 (select i)) (z.2 (select i)) =
    letter (m' z.1 i) (z.2 (select i))
  rw [show m z.1 (select i) = m' z.1 i from physical_mask_shift d off n N hn coin A z.1 i]

/-- The narrowed physical window carries exactly the true local Law for
the same entrance and continuation parameters. -/
theorem shifted_group_component_rn {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → ℝ) (mr : Measurable r) (ir : Integrable r μ) (hr : ∀ y, 0 ≤ r y)
    (h1 : (∫ y, r y ∂μ) = 1) (hν : μ.withDensity (fun y => ENNReal.ofReal (r y)) = ν)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (coin : Key → Ω → Bool)
    (mc : ∀ k, Measurable (coin k)) (hi : iIndepFun coin ρ)
    (a q : ℝ) (ha : 0≤a) (ha1 : a≤1) (hq0 : 0≤q)
    (hA : ∀ j, ρ (coin (j,(false,0)) ⁻¹' {true}) = ENNReal.ofReal a)
    (hQ : ∀ k j, ρ (coin (k+j,(true,k)) ⁻¹' {true}) = ENNReal.ofReal q)
    (off n N d : ℕ) (hn : off+n≤N) (p : Fin (d+1) → ℝ) (hp : ∀ m, 0≤p m) (hp1 : ∑ m,p m=1)
    (hval : ∀ m : Fin (d+1), p m = q^(m:ℕ) * (if (m:ℕ)=d then 1 else 1-q))
    (A : Finset ℕ) (hA' : A ⊆ Finset.range n)
    (hfit : ∀ j ∈ A, j+(d+1) ≤ n) (y₀ : Y) :
    let select (i : Fin n) : Fin N := ⟨off+i,by have := i.isLt; omega⟩
    (rendered μ ν ρ (physicalMask d coin (A.map (offEmb off)) N)).map
      (fun (y : Fin N → Y) i => y (select i)) =
      (Measure.pi (fun _ : Fin n => μ)).withDensity
        (fun y => ENNReal.ofReal (∑ S ∈ A.powerset,
          RareGroupEnvelope.component p (fun j : Fin (d+1) => (j:ℕ)+1) r a A S (extendWord y₀ n y))) := by
  dsimp only
  rw [shifted_group_law μ ν ρ d off n N hn coin mc A]
  have hiShift : iIndepFun (coin ∘ shiftKey off) ρ := hi.precomp (g := shiftKey off) (shiftKey_injective off)
  refine physical_group_component_rn μ ν r mr ir hr h1 hν ρ (coin ∘ shiftKey off)
    (fun k => mc (shiftKey off k)) hiShift a q ha ha1 hq0 ?_ ?_ n d p hp hp1 hval A hA' hfit y₀
  · intro j
    exact hA (off+j)
  · intro k j
    simpa [shiftKey,Function.comp_apply,Nat.add_assoc] using hQ (off+k) j
end RareShiftedGroup
