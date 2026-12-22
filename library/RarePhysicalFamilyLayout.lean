module

public import RarePhysicalFamilyApprox

@[expose] public section

namespace RarePhysicalFamilyApprox

/-- Build the exact finite-coordinate layout from ordinary contiguous
interval membership; empty fibers, including zero residual, are allowed. -/
noncomputable def Layout.ofIntervals {G : Type*} {N : ℕ} (obsGrp : Fin N → G)
    (start size : G → ℕ) (inside : ∀ g, start g+size g≤N)
    (hcover : ∀ i (g : G), obsGrp i=g ↔ start g ≤ i.val ∧ i.val < start g + size g) :
    Layout obsGrp := by
  let e (g : G) : Fin (size g) ≃ {i : Fin N // obsGrp i=g} :=
    { toFun := fun j => ⟨⟨start g+j.1,by have := inside g; have := j.isLt; omega⟩,
      (hcover _ g).2 ⟨by change start g ≤ start g+j.val; omega,
        by change start g+j.val < start g+size g; have := j.isLt; omega⟩⟩
      invFun := fun i => ⟨i.1.val-start g, by
        obtain ⟨hl,hh⟩ := (hcover _ g).1 i.2
        omega⟩
      left_inv := fun j => Fin.ext (by change start g+j.val-start g=j.val; omega)
      right_inv := fun i => Subtype.ext (Fin.ext (by
        obtain ⟨hl,_⟩ := (hcover _ g).1 i.2
        change start g+(i.1.val-start g)=i.1.val
        omega)) }
  exact ⟨size,start,inside,e,fun _ _ => rfl⟩

/-- Ordinary fixed-width block fibers with residual last block. -/
def quotientGroup (N B : ℕ) (i : Fin N) : Fin (N/B+1) :=
  ⟨i.val/B, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩

theorem quotientGroup_cover (N B : ℕ) (hB : 0<B) (i : Fin N)
    (g : Fin (N/B+1)) :
    quotientGroup N B i=g ↔ (g:ℕ)*B ≤ i.val ∧ i.val < (g:ℕ)*B+min B (N-(g:ℕ)*B) := by
  have hmax : (g:ℕ)*B ≤ N := by
    have hg : (g:ℕ) ≤ N/B := Nat.le_of_lt_succ g.isLt
    exact (Nat.mul_le_mul_right B hg).trans (Nat.div_mul_le_self N B)
  have hf : quotientGroup N B i=g ↔ i.val/B=g.val := ⟨congrArg Fin.val,fun h => Fin.ext h⟩
  rw [hf]
  constructor
  · intro h
    have hq := Nat.div_add_mod i.val B
    have hm := Nat.mod_lt i.val hB
    rw [h,Nat.mul_comm B (g:ℕ)] at hq
    have hi := i.isLt
    omega
  · rintro ⟨hl,hr⟩
    apply Nat.div_eq_of_lt_le hl
    rw [Nat.add_mul,one_mul]
    exact hr.trans_le (Nat.add_le_add_left (min_le_left _ _) _)

noncomputable def quotientLayout (N B : ℕ) (hB : 0<B) : Layout (quotientGroup N B) :=
  Layout.ofIntervals (quotientGroup N B) (fun g => (g:ℕ)*B)
    (fun g => min B (N-(g:ℕ)*B))
    (fun g => by
      have h := (Nat.mul_le_mul_right B (Nat.le_of_lt_succ g.isLt)).trans (Nat.div_mul_le_self N B)
      omega)
    (fun i g => quotientGroup_cover N B hB i g)

end RarePhysicalFamilyApprox

namespace RarePhysicalFamilyApprox

def shiftedQuotientGroup (N B D : ℕ) (i : Fin N) : Fin ((N+D)/B+1) :=
  quotientGroup (N+D) B ⟨i.val+D,by have := i.isLt; omega⟩

def shiftedStart (B D g : ℕ) := g*B-D
def shiftedEnd (N B D g : ℕ) := min N ((g+1)*B-D)

theorem shiftedStart_le_end (N B D : ℕ) (g : Fin ((N+D)/B+1)) :
    shiftedStart B D g ≤ shiftedEnd N B D g := by
  have h := (Nat.mul_le_mul_right B (Nat.le_of_lt_succ g.isLt)).trans (Nat.div_mul_le_self (N+D) B)
  unfold shiftedStart shiftedEnd
  have h' : (g:ℕ)*B ≤ ((g:ℕ)+1)*B := Nat.mul_le_mul_right B (Nat.le_succ _)
  omega

theorem shiftedQuotientGroup_cover (N B D : ℕ) (hB : 0<B) (i : Fin N)
    (g : Fin ((N+D)/B+1)) :
    shiftedQuotientGroup N B D i=g ↔ shiftedStart B D g ≤ i.val ∧ i.val < shiftedEnd N B D g := by
  let j : Fin (N+D) := ⟨i.val+D,by have := i.isLt; omega⟩
  have H := quotientGroup_cover (N+D) B hB j g
  have Hmax := (Nat.mul_le_mul_right B (Nat.le_of_lt_succ g.isLt)).trans (Nat.div_mul_le_self (N+D) B)
  change quotientGroup (N+D) B j=g ↔ _
  rw [H]
  have he : ((g:ℕ)+1)*B=(g:ℕ)*B+B := by rw [Nat.add_mul,one_mul]
  unfold shiftedStart shiftedEnd
  dsimp only [j]
  rw [he]
  have := i.isLt
  omega

/-- A displaced block partition supports strips centered at the genuine
cuts, with the beginning and ending intervals clipped to the raw word. -/
noncomputable def shiftedQuotientLayout (N B D : ℕ) (hB : 0<B) :
    Layout (shiftedQuotientGroup N B D) :=
  Layout.ofIntervals (shiftedQuotientGroup N B D) (fun g => shiftedStart B D g)
    (fun g => shiftedEnd N B D g-shiftedStart B D g)
    (fun g => by
      have h := shiftedStart_le_end N B D g
      have e : shiftedEnd N B D g ≤ N := min_le_left _ _
      omega)
    (fun i g => by
      rw [shiftedQuotientGroup_cover N B D hB i g]
      have h := shiftedStart_le_end N B D g
      omega)

end RarePhysicalFamilyApprox

namespace RarePhysicalFamilyApprox
open Set

/-- Relabel the occupied fibers injectively and add empty fibers for the
missing labels. This permits both the strip and interior spatial layouts
to use a common latent group-label type. -/
noncomputable def Layout.relabel {G H : Type*} {N : ℕ} {obsGrp : Fin N → G}
    (L : Layout obsGrp) (e : G ↪ H) : Layout (e ∘ obsGrp) := by
  classical
  let start (h : H) := if he : ∃ g, e g=h then L.start (Classical.choose he) else 0
  let size (h : H) := if he : ∃ g, e g=h then L.size (Classical.choose he) else 0
  have hL (i : Fin N) (g : G) :
      obsGrp i=g ↔ L.start g ≤ i.val ∧ i.val < L.start g + L.size g := by
    constructor
    · intro h
      let j := (L.enum g).symm ⟨i,h⟩
      have hj : (L.enum g j).1=i :=
        congrArg Subtype.val ((L.enum g).apply_symm_apply ⟨i,h⟩)
      have ha := L.index g j
      rw [hj] at ha
      have hl := j.isLt
      omega
    · rintro ⟨hl,hr⟩
      let j : Fin (L.size g) := ⟨i.val-L.start g,by omega⟩
      have he : (L.enum g j).1=i := Fin.ext (by
        have hh := L.index g j
        change ((L.enum g j).1 : ℕ) = L.start g+j.val at hh
        have hv : j.val = i.val - L.start g := rfl
        omega)
      rw [← he]
      exact (L.enum g j).2
  refine Layout.ofIntervals (e ∘ obsGrp) start size ?_ ?_
  · intro h
    by_cases he : ∃ g, e g=h
    · simpa only [start,size,dite_eq_left he] using L.inside (Classical.choose he)
    · simp only [start,size,dite_eq_right he,Nat.zero_add,Nat.zero_le]
  · intro i h
    by_cases he : ∃ g, e g=h
    · have hq := Classical.choose_spec he
      change e (obsGrp i)=h ↔ _
      rw [← hq]
      have he' : ∃ g, e g=e (Classical.choose he) := ⟨_,rfl⟩
      have hc : Classical.choose he'=Classical.choose he := e.injective (Classical.choose_spec he')
      rw [e.injective.eq_iff,hL]
      simp only [start,size,dite_eq_left he',hc]
    · have hh : ¬e (obsGrp i)=h := fun h' => he ⟨_,h'⟩
      simp [Function.comp_apply,start,size,he,hh]
end RarePhysicalFamilyApprox

namespace RarePhysicalFamilyApprox

abbrev ScheduleG (N B D : ℕ) := Bool × Fin ((N+D)/B+1)

def scheduleQuot (N B D j : ℕ) : Fin ((N+D)/B+1) :=
  ⟨min j (N+D)/B,Nat.lt_succ_of_le (Nat.div_le_div_right (min_le_right _ _))⟩

def scheduleGroup (N B D j : ℕ) : ScheduleG N B D :=
  let i := min j N
  if i % B < B-D then (true,scheduleQuot N B D i)
  else (false,scheduleQuot N B D (i+D))

def scheduleObs (N B D : ℕ) (b : Bool) (i : Fin N) : ScheduleG N B D :=
  (b,scheduleQuot N B D (if b then i.val else i.val+D))

/-- The actual D-capped support of each virtual interior or boundary strip
group is confined to its own ordinary or D-displaced observation block.
The two spatial layouts may overlap one another. -/
theorem schedule_window_fit (N B D : ℕ) (hB : 0<B) (hDB : 2*D≤B)
    (j : ℕ) (i : Fin N) (hji : j ≤ i.val) (hij : i.val < j+D) :
    scheduleObs N B D (scheduleGroup N B D j).1 i = scheduleGroup N B D j := by
  classical
  have hj : j≤N := hji.trans i.isLt.le
  have hi : i.val≤N := i.isLt.le
  have hdj : j+D≤N+D := by omega
  have hdi : i.val+D≤N+D := by omega
  let k := j/B
  let R := j%B
  have hr : R < B := Nat.mod_lt _ hB
  have hrep : k*B+R=j := by
    change j/B*B+j%B=j
    rw [Nat.mul_comm (j/B) B]
    exact Nat.div_add_mod j B
  have hsub : B-D+D=B := Nat.sub_add_cancel (by omega)
  unfold scheduleGroup scheduleObs
  simp only [min_eq_left hj]
  split
  next hl =>
    have hm : i.val/B=k := by
      apply Nat.div_eq_of_lt_le (by omega : k*B ≤ i.val)
      rw [Nat.add_mul,one_mul]
      change R < B-D at hl
      omega
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change min i.val (N+D)/B = min j (N+D)/B
      rw [min_eq_left (by omega : i.val≤N+D),min_eq_left (by omega : j≤N+D)]
      exact hm
  next hl =>
    have hLow : (k+1)*B ≤ j+D := by
      rw [Nat.add_mul,one_mul]
      change ¬ R<B-D at hl
      omega
    have hUp : i.val+D < (k+2)*B := by
      rw [Nat.add_mul]
      omega
    have hm : (i.val+D)/B=k+1 := by
      apply Nat.div_eq_of_lt_le (by omega : (k+1)*B ≤ i.val+D)
      exact hUp
    have hjd : (j+D)/B=k+1 := by
      apply Nat.div_eq_of_lt_le hLow
      exact (by omega : j+D ≤ i.val+D).trans_lt hUp
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change min (i.val+D) (N+D)/B = min (j+D) (N+D)/B
      rw [min_eq_left hdi,min_eq_left hdj,hm,hjd]

end RarePhysicalFamilyApprox

namespace RarePhysicalFamilyApprox

def scheduleCuts (N B D : ℕ) : Finset ℕ :=
  ((Finset.range (N/B+1)).image (fun k => k*B)) ∪
    ((Finset.range (N/B+1)).image (fun k => k*B+(B-D)))

theorem scheduleCuts_card (N B D : ℕ) :
    (scheduleCuts N B D).card ≤ 2*(N/B+1) := by
  unfold scheduleCuts
  have h := Finset.card_union_le ((Finset.range (N/B+1)).image (fun k => k*B))
    ((Finset.range (N/B+1)).image (fun k => k*B+(B-D)))
  have h₁ : ((Finset.range (N/B+1)).image (fun k => k*B)).card ≤ N/B+1 :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  have h₂ : ((Finset.range (N/B+1)).image (fun k => k*B+(B-D))).card ≤ N/B+1 :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  omega

theorem shifted_div_in_strip (B D j : ℕ) (hB : 0<B) (hD : D≤B)
    (hj : B-D ≤ j%B) : (j+D)/B = j/B+1 := by
  let k := j/B
  have hh : k*B+j%B=j := by
    change j/B*B+j%B=j
    rw [Nat.mul_comm (j/B) B]
    exact Nat.div_add_mod j B
  have hr := Nat.mod_lt j hB
  have hs : B-D+D=B := Nat.sub_add_cancel hD
  apply Nat.div_eq_of_lt_le
  · change (k+1)*B≤j+D
    rw [Nat.add_mul,one_mul]
    omega
  · rw [show j/B+1+1=j/B+2 by omega,Nat.add_mul]
    change j+D < k*B+2*B
    omega

theorem scheduleCuts_covers (N B D : ℕ) (hB : 0<B) (hD : D≤B) (j : ℕ)
    (hne : scheduleGroup N B D j ≠ scheduleGroup N B D (j+1)) :
    j+1 ∈ scheduleCuts N B D := by
  classical
  have hJ : j<N := by
    by_contra! hn
    apply hne
    simp [scheduleGroup,min_eq_right hn,min_eq_right (show N≤j+1 by omega)]
  have hJ' : j+1≤N := by omega
  let k := j/B
  let R := j%B
  have hr : R<B := Nat.mod_lt _ hB
  have hh : k*B+R=j := by
    change j/B*B+j%B=j
    rw [Nat.mul_comm (j/B) B]
    exact Nat.div_add_mod j B
  have hkN (j' : ℕ) (hj' : j'≤N) : j'/B ≤ N/B := Nat.div_le_div_right hj'
  by_cases hR : R+1=B
  · have hNew : j+1=(k+1)*B := by rw [Nat.add_mul,one_mul]; omega
    have hk : (j+1)/B=k+1 := by rw [hNew, Nat.mul_div_cancel _ hB]
    have hk' := hkN (j+1) hJ'
    rw [hk] at hk'
    apply Finset.mem_union.mpr
    exact Or.inl (Finset.mem_image.mpr ⟨k+1,Finset.mem_range.mpr (by omega),hNew.symm⟩)
  have hk : (j+1)/B=k := by
    apply Nat.div_eq_of_lt_le (by omega : k*B ≤ j+1)
    rw [Nat.add_mul,one_mul]
    omega
  have hmod : (j+1)%B=R+1 := by
    have H := Nat.div_add_mod (j+1) B
    rw [hk,Nat.mul_comm B k] at H
    omega
  by_cases hstep : R+1=B-D
  · have he : j+1=k*B+(B-D) := by omega
    have hk' := hkN j hJ.le
    change k≤N/B at hk'
    apply Finset.mem_union.mpr
    exact Or.inr (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),he.symm⟩)
  exfalso
  apply hne
  have hm : (j%B < B-D) ↔ ((j+1)%B < B-D) := by
    change R < B-D ↔ _
    rw [hmod]
    omega
  unfold scheduleGroup
  simp only [min_eq_left hJ.le,min_eq_left hJ']
  by_cases hclass : j%B < B-D
  · simp only [ite_eq_left hclass,ite_eq_left (hm.mp hclass)]
    congr 1
    apply Fin.ext
    change min j (N+D)/B=min (j+1) (N+D)/B
    rw [min_eq_left (by omega : j≤N+D),min_eq_left (by omega : j+1≤N+D),hk]
  · have hn' : ¬ (j+1)%B < B-D := by tauto
    simp only [ite_eq_right hclass,ite_eq_right hn']
    congr 1
    apply Fin.ext
    change min (j+D) (N+D)/B = min (j+1+D) (N+D)/B
    rw [min_eq_left (by omega : j+D≤N+D),min_eq_left (by omega : j+1+D≤N+D),
      shifted_div_in_strip B D j hB hD (by omega),shifted_div_in_strip B D (j+1) hB hD (by omega),hk]

end RarePhysicalFamilyApprox

namespace RarePhysicalFamilyApprox
open RareGroupedSource RareShiftedGroup

def terminalOmit (N B D : ℕ) : Finset ℕ := Finset.Ico (N/B*B-D) N

theorem terminalOmit_card (N B D : ℕ) (hB : 0<B) (hD : D≤B) :
    (terminalOmit N B D).card ≤ 2*B := by
  unfold terminalOmit
  rw [Nat.card_Ico]
  have h := Nat.div_add_mod N B
  rw [Nat.mul_comm B (N/B)] at h
  have hm := Nat.mod_lt N hB
  omega

theorem terminalRetained_fit (N B D j : ℕ) (_hD : 0<D)
    (hj : j ∈ Finset.range N \ terminalOmit N B D) : j+D≤N := by
  obtain ⟨hj,hjn⟩ := Finset.mem_sdiff.mp hj
  have hN := Finset.mem_range.mp hj
  have hJ : j < N/B*B-D := by
    by_contra! h
    exact hjn (Finset.mem_Ico.mpr ⟨h,hN⟩)
  have hB := Nat.div_mul_le_self N B
  omega

noncomputable def localAllowed {G : Type*} [DecidableEq G] {N : ℕ} {obsGrp : Fin N → G}
    (L : Layout obsGrp) (A : Finset ℕ) (grp : ℕ → G) (g : G) : Finset ℕ :=
  (subsetGroup A grp g).image (fun j => j-L.start g)

theorem layout_location {G : Type*} {N : ℕ} {obsGrp : Fin N → G}
    (L : Layout obsGrp) (i : Fin N) (g : G) (he : obsGrp i=g) :
    L.start g ≤ i.val ∧ i.val < L.start g+L.size g := by
  let j := (L.enum g).symm ⟨i,he⟩
  have hj : (L.enum g j).1=i := congrArg Subtype.val ((L.enum g).apply_symm_apply ⟨i,he⟩)
  have ha := L.index g j
  rw [hj] at ha
  have hl := j.isLt
  omega

/-- Pull back actual physical starts to each contiguous local window. It
proves exactly the three layout obligations used by affine comparison. -/
theorem localAllowed_exact {G : Type*} [DecidableEq G] {N : ℕ}
    {obsGrp : Fin N → G} (L : Layout obsGrp) (A : Finset ℕ) (grp : ℕ → G)
    (pick : G → Bool) (b : Bool) (D : ℕ) (hD : 0<D)
    (hN : ∀ j ∈ A, j+D≤N)
    (hwin : ∀ j ∈ A, pick (grp j)=b → ∀ i : Fin N, j ≤ i.val → i.val < j+D → obsGrp i=grp j)
    (g : G) (hg : pick g=b) :
    subsetGroup A grp g = (localAllowed L A grp g).map (offEmb (L.start g)) ∧
    localAllowed L A grp g ⊆ Finset.range (L.size g) ∧
    ∀ j ∈ localAllowed L A grp g, j+D≤L.size g := by
  classical
  have hfit (j : ℕ) (hj : j ∈ subsetGroup A grp g) :
      L.start g≤j ∧ j+D≤L.start g+L.size g := by
    obtain ⟨hjA,he⟩ := Finset.mem_filter.mp hj
    have hn := hN j hjA
    let i : Fin N := ⟨j,by omega⟩
    let k : Fin N := ⟨j+D-1,by omega⟩
    have hI := layout_location L i g ((hwin j hjA (he.symm ▸ hg) i (by rfl) (by
      change j<j+D; omega)).trans he)
    have hK := layout_location L k g ((hwin j hjA (he.symm ▸ hg) k (by
      change j≤j+D-1; omega) (by change j+D-1<j+D; omega)).trans he)
    change L.start g≤j ∧ j<L.start g+L.size g at hI
    change L.start g≤j+D-1 ∧ j+D-1<L.start g+L.size g at hK
    omega
  refine ⟨?_,?_,?_⟩
  · ext j
    constructor
    · intro hj
      refine Finset.mem_map.mpr ⟨j-L.start g,Finset.mem_image.mpr ⟨j,hj,rfl⟩,?_⟩
      change L.start g+(j-L.start g)=j
      have := (hfit j hj).1
      omega
    · intro hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨j',hj',rfl⟩ := Finset.mem_image.mp hk
      have he : offEmb (L.start g) (j'-L.start g) = j' := by
        change L.start g+(j'-L.start g)=j'
        have := (hfit j' hj').1
        omega
      rw [he]
      exact hj'
  · intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    have h' := hfit j hj
    rw [Finset.mem_range]
    omega
  · intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    have h' := hfit j hj
    omega

end RarePhysicalFamilyApprox

namespace RarePhysicalFamilyApprox
open RareGroupedSource RareGroupLikelihood

def ordinaryLabel (N B D : ℕ) : Fin (N/B+1) ↪ ScheduleG N B D :=
  ⟨fun i => (true,⟨i.val,(Nat.lt_of_lt_of_le i.isLt
      (Nat.succ_le_succ (Nat.div_le_div_right (show N≤N+D by omega))))⟩),
    fun i j e => Fin.ext (congrArg (fun k : ScheduleG N B D => k.2.val) e)⟩

def shiftedLabel (N B D : ℕ) : Fin ((N+D)/B+1) ↪ ScheduleG N B D :=
  ⟨(false,·),fun _ _ h => congrArg Prod.snd h⟩

theorem ordinary_labels (N B D : ℕ) :
    ordinaryLabel N B D ∘ quotientGroup N B = scheduleObs N B D true := by
  funext i
  apply Prod.ext
  · rfl
  · apply Fin.ext
    change i.val/B = min i.val (N+D)/B
    have hi := i.isLt
    rw [min_eq_left (by omega : i.val≤N+D)]

theorem shifted_labels (N B D : ℕ) :
    shiftedLabel N B D ∘ shiftedQuotientGroup N B D = scheduleObs N B D false := by
  funext i
  apply Prod.ext
  · rfl
  · apply Fin.ext
    change (i.val+D)/B = min (i.val+D) (N+D)/B
    have hi := i.isLt
    rw [min_eq_left (by omega : i.val+D≤N+D)]

noncomputable def selectedScheduleLayout (N B D : ℕ) (hB : 0<B) (b : Bool) :
    Layout (scheduleObs N B D b) := by
  cases b
  · rw [← shifted_labels]
    exact (shiftedQuotientLayout N B D hB).relabel (shiftedLabel N B D)
  · rw [← ordinary_labels]
    exact (quotientLayout N B hB).relabel (ordinaryLabel N B D)

theorem schedule_physical_fit {Ω : Type*} (N B D d : ℕ)
    (hB : 0<B) (hD : D=d+1) (hDB : 2*D≤B) (coin : Key → Ω → Bool) (b : Bool) :
    ∀ g w i, g.1=b →
       physicalMask d coin (subsetGroup (Finset.range N \ terminalOmit N B D)
         (scheduleGroup N B D) g) N w i=true → scheduleObs N B D b i=g := by
  classical
  apply mask_fit_of_windows d N coin _ _ Prod.fst b _
  intro j hj hjb i hji hij
  have h := schedule_window_fit N B D hB hDB j i hji (by simpa only [hD] using hij)
  rw [hjb] at h
  exact h

theorem schedule_localAllowed_exact (N B D : ℕ) (hB : 0<B) (hD : 0<D) (hDB : 2*D≤B)
    (b : Bool) (g : ScheduleG N B D) (hg : g.1=b) :
    let L := selectedScheduleLayout N B D hB b
    let A := Finset.range N \ terminalOmit N B D
    let Ag := localAllowed L A (scheduleGroup N B D) g
    subsetGroup A (scheduleGroup N B D) g = Ag.map (RareShiftedGroup.offEmb (L.start g)) ∧
      Ag ⊆ Finset.range (L.size g) ∧ ∀ j ∈ Ag, j+D≤L.size g := by
  refine localAllowed_exact (selectedScheduleLayout N B D hB b) _ _ Prod.fst b D hD
    (fun j hj => terminalRetained_fit N B D j hD hj) ?_ g hg
  intro j _ hjb i hji hij
  have h := schedule_window_fit N B D hB hDB j i hji hij
  rw [hjb] at h
  exact h
end RarePhysicalFamilyApprox

namespace RarePhysicalFamilyApprox

theorem quotientLayout_size_le (N B : ℕ) (hB : 0<B) (g : Fin (N/B+1)) :
    (quotientLayout N B hB).size g ≤ B := min_le_left _ _

theorem shiftedQuotientLayout_size_le (N B D : ℕ) (hB : 0<B) (g : Fin ((N+D)/B+1)) :
    (shiftedQuotientLayout N B D hB).size g ≤ B := by
  change shiftedEnd N B D g-shiftedStart B D g ≤ B
  unfold shiftedEnd shiftedStart
  rw [Nat.add_mul,one_mul]
  omega

theorem relabel_size_le {G H : Type*} {N : ℕ} {obsGrp : Fin N → G}
    (L : Layout obsGrp) (e : G ↪ H) (B : ℕ)
    (h : ∀ g, L.size g≤B) (j : H) :
    (L.relabel e).size j≤B := by
  classical
  change (if he : ∃ g, e g=j then L.size (Classical.choose he) else 0)≤B
  split
  · exact h _
  · exact Nat.zero_le _

private theorem layout_cast_size {G : Type*} {N : ℕ} {x y : Fin N → G}
    (he : x=y) (L : Layout x) (g : G) :
    (cast (congrArg Layout he) L).size g = L.size g := by cases he; rfl

theorem scheduleLayout_size_le (N B D : ℕ) (hB : 0<B) (b : Bool) (g : ScheduleG N B D) :
    (selectedScheduleLayout N B D hB b).size g≤B := by
  cases b
  · change (cast (congrArg Layout (shifted_labels N B D))
      ((shiftedQuotientLayout N B D hB).relabel (shiftedLabel N B D))).size g≤B
    rw [layout_cast_size (shifted_labels N B D)]
    exact relabel_size_le _ _ _ (shiftedQuotientLayout_size_le N B D hB) _
  · change (cast (congrArg Layout (ordinary_labels N B D))
      ((quotientLayout N B hB).relabel (ordinaryLabel N B D))).size g≤B
    rw [layout_cast_size (ordinary_labels N B D)]
    exact relabel_size_le _ _ _ (quotientLayout_size_le N B hB) _

def allScheduleStarts (N B D : ℕ) := Finset.range N \ terminalOmit N B D

noncomputable def selectedScheduleStarts (N B D : ℕ) (hB : 0<B) (b : Bool)
    (g : ScheduleG N B D) : Finset ℕ :=
  if g.1=b then
    localAllowed (selectedScheduleLayout N B D hB b) (allScheduleStarts N B D) (scheduleGroup N B D) g
  else ∅

theorem scheduleStarts_card (N B D : ℕ) (hB : 0<B) (hD : 0<D) (hDB : 2*D≤B)
    (b : Bool) (g : ScheduleG N B D) (hg : g.1=b) :
    (selectedScheduleStarts N B D hB b g).card ≤ B := by
  have h := (schedule_localAllowed_exact N B D hB hD hDB b g hg).2.1
  have he : selectedScheduleStarts N B D hB b g =
      localAllowed (selectedScheduleLayout N B D hB b) (allScheduleStarts N B D) (scheduleGroup N B D) g :=
    ite_eq_left hg
  rw [he]
  exact ((Finset.card_le_card h).trans_eq (Finset.card_range _)).trans
    (scheduleLayout_size_le N B D hB b g)

end RarePhysicalFamilyApprox
