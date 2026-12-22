module

public import RareActualStationaryGroup
public import RareGroupProductNorm

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace RareRawPathLaw
theorem visitLen_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D : ℕ) (hD : 0 < D)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (mc : ∀ j, Measurable (coin j))
    (hc : iIndepFun coin μ) (q : ℝ≥0∞)
    (hq : ∀ k j, μ (coin (k+j,(true,k)) ⁻¹' {true}) = q)
    (k l : ℕ) (hl : 0 < l) (hlD : l ≤ D) :
    μ ((fun w => visitLen D hD coin w k) ⁻¹' {l}) =
      q^(l-1) * (if l=D then 1 else 1-q) := by
  classical
  let c (j : ℕ) := coin (k+j,(true,k))
  have hi : iIndepFun c μ := hc.precomp (show Function.Injective (fun j : ℕ => (k+j,(true,k))) by
    intro a b eq
    exact Nat.add_left_cancel (congrArg Prod.fst eq))
  let B := Finset.Ico 1 l
  let C := if l=D then B else insert l B
  let b (j : ℕ) : Bool := decide (j<l)
  have hE : ((fun w => visitLen D hD coin w k) ⁻¹' ({l} : Set ℕ)) = ⋂ j ∈ C, c j ⁻¹' {b j} := by
    ext ω
    let L := visitLen D hD coin ω k
    change L=l ↔ _
    obtain ⟨hL,hld,he,hpre⟩ := visitLen_spec D hD coin ω k
    change 0<L at hL
    change L≤D at hld
    change L=D ∨ c L ω=false at he
    change ∀ j, 0<j → j<L → c j ω=true at hpre
    simp only [mem_iInter,mem_preimage,mem_singleton_iff]
    constructor
    · intro h j hj
      by_cases e : l=D
      · have hjB : j ∈ B := by simpa only [C,e,ite_true] using hj
        have hj' : 1 ≤ j ∧ j < l := Finset.mem_Ico.mp hjB
        simpa [b,hj'.2] using hpre j (by omega) (by omega)
      · have hj' : j=l ∨ (1 ≤ j ∧ j < l) := by simpa [C,B,e] using hj
        rcases hj' with rfl|hj'
        · have hf : c j ω=false := by simpa [h] using he.resolve_left (by omega)
          simpa [b] using hf
        · simpa [b,hj'.2] using hpre j (by omega) (by omega)
    · intro h
      have hp (j : ℕ) (hj : 0<j) (hj' : j<l) : c j ω=true := by
        have hjB : j ∈ B := Finset.mem_Ico.mpr ⟨by omega,hj'⟩
        have hjC : j ∈ C := by by_cases e : l=D <;> simp [C,e,hjB]
        simpa [b,hj'] using h j hjC
      have ht : l=D ∨ c l ω=false := by
        by_cases e : l=D
        · exact Or.inl e
        · have hlC : l ∈ C := by simp [C,e]
          exact Or.inr (by simpa [b] using h l hlC)
      have hh : L ≤ l := Nat.find_min' _ ⟨hl,ht⟩
      apply le_antisymm hh (le_of_not_gt ?_)
      intro hlt
      have := hp L hL hlt
      exact he.elim (by omega) (by simp [this])
  rw [hE, hi.measure_inter_preimage_eq_mul C (fun _ _ => measurableSet_singleton _)]
  have hP : (∏ j ∈ B, μ (c j ⁻¹' {b j}))=q^(l-1) := by
    rw [← show B.card = l-1 by simp [B]]
    exact Finset.prod_eq_pow_card (fun j hj => by
      have hj' := (Finset.mem_Ico.mp hj).2
      simpa [b,hj'] using hq k j)
  split_ifs with e
  · simpa [C,e] using hP
  · have hn : l ∉ B := by simp [B]
    rw [show C=insert l B by simp [C,e],Finset.prod_insert hn,hP,mul_comm]
    congr 1
    have he : c l ⁻¹' ({false}:Set Bool) = (c l ⁻¹' ({true}:Set Bool))ᶜ := by
      ext ω
      cases h : c l ω <;> simp [h]
    simp only [b,lt_self_iff_false,decide_false]
    rw [he, measure_compl,measure_univ,hq]
    · exact mc _ (measurableSet_singleton true)
    · exact measure_ne_top _ _

theorem marks_attempts_independent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D : ℕ) (hD : 0 < D)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (mc : ∀ j, Measurable (coin j))
    (hc : iIndepFun coin μ) :
    iIndepFun (fun i : Bool × ℕ => fun w =>
      if i.1 then visitLen D hD coin w i.2 else (coin (i.2,(false,0)) w).toNat) μ := by
  let β (i : Bool × ℕ) := {j : ℕ // i.1 = true ∨ j = i.2}
  let addr (x : (i : Bool × ℕ) × β i) : ℕ × (Bool × ℕ) :=
    if x.1.1 then (x.2,(true,x.1.2)) else (x.1.2,(false,0))
  have ha : Function.Injective addr := by
    rintro ⟨⟨a,k⟩,⟨j,hj⟩⟩ ⟨⟨b,l⟩,⟨m,hm⟩⟩ eq
    cases a <;> cases b
    · have e : k=l := congrArg Prod.fst eq
      subst l
      have e' : j=m := (hj.resolve_left (by simp)).trans (hm.resolve_left (by simp)).symm
      subst m; rfl
    · exact False.elim (by simpa [addr] using congrArg (fun x => x.2.1) eq)
    · exact False.elim (by simpa [addr] using congrArg (fun x => x.2.1) eq)
    · have e : k=l := congrArg (fun x => x.2.2) eq
      have e' : j=m := congrArg Prod.fst eq
      subst l; subst m; rfl
  let T (i : Bool × ℕ) (v : β i → Bool) : ℕ :=
    if h : i.1 = true then visitLen D hD (fun c w => w ⟨c.1,Or.inl h⟩) v i.2
    else (v ⟨i.2,Or.inr rfl⟩).toNat
  have mT (i : Bool × ℕ) : Measurable (T i) := by
    unfold T
    split
    · exact visitLen_measurable D hD _ (fun _ => measurable_pi_apply _) _
    · exact (measurable_of_countable Bool.toNat).comp (measurable_pi_apply _)
  have H := (RareGroupProductNorm.independent_windows μ coin mc hc addr ha).comp T mT
  convert H using 1
  funext i w
  rcases i with ⟨b,k⟩
  cases b
  · rfl
  · change visitLen D hD coin w k =
      visitLen D hD (fun c v => v ⟨c.1,Or.inl rfl⟩)
        (fun j : β (true,k) => coin (addr ⟨(true,k),j⟩) w) k
    unfold visitLen
    rfl


end RareRawPathLaw
