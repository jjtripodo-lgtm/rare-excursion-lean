module

public import RareGroupEnvelope
public import RareGroupDensity

@[expose] public section

open scoped BigOperators ENNReal
namespace RareGroupMarginal
theorem restrict_marks {I L R : Type*} [Fintype I] [DecidableEq I] [Fintype L] [CommSemiring R]
    (p : I → L → R) (hp : ∀ i, ∑ l, p i l = 1)
    (P : I → Prop) [DecidablePred P]
    (F : (Subtype P → L) → R) :
    (∑ f : I → L, (∏ i, p i (f i)) * F (fun i => f i)) =
      ∑ f : Subtype P → L, (∏ i : Subtype P, p i (f i)) * F f := by
  classical
  let e := Equiv.piEquivPiSubtypeProd P (fun _ => L)
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  have hprod (h : {i // ¬ P i} → L) :
      (∏ i, p i (e.symm (g,h) i)) =
       (∏ i : Subtype P, p i (g i)) * ∏ i : {i // ¬ P i}, p i (h i) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype P]
    congr 1 <;> apply Finset.prod_congr rfl <;> intro i _ <;>
      simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  have hg (h : {i // ¬ P i} → L) :
      (fun i : Subtype P => e.symm (g,h) i) = g := by
    funext i
    simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  simp_rw [hprod,hg]
  simp only [mul_right_comm (∏ i : Subtype P, p i (g i)), ← Finset.mul_sum]
  simp only [← Fintype.piFinset_univ]
  rw [← Finset.prod_univ_sum (fun _ : {i // ¬ P i} => (Finset.univ : Finset L)) (fun i l => p i l)]
  simp [hp]
end RareGroupMarginal
