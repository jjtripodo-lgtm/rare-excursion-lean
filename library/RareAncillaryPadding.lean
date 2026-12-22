module

public import RareDensityLift
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace RareAncillaryPadding
open RareGroupLikelihood
variable {Y : Type*} [MeasurableSpace Y]

def tail (n : ℕ) (w : ℕ → Y) : ℕ → Y := fun i => w (n+i)
def split (n : ℕ) (w : ℕ → Y) : (Fin n → Y) × (ℕ → Y) := (observedPrefix n w,tail n w)
def append (n : ℕ) (pr : (Fin n → Y) × (ℕ → Y)) (i : ℕ) : Y :=
  if h : i<n then pr.1 ⟨i,h⟩ else pr.2 (i-n)

theorem split_measurable (n : ℕ) : Measurable (split (Y:=Y) n) :=
  (Measurable.of_eval (fun i : Fin n => measurable_pi_apply (i:ℕ))).prodMk
    (Measurable.of_eval (fun i => measurable_pi_apply (n+i)))

theorem append_measurable (n : ℕ) : Measurable (append (Y:=Y) n) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i<n
  · simpa [append,h,Function.comp_def] using (measurable_pi_apply (⟨i,h⟩:Fin n)).comp
      (measurable_fst : Measurable (Prod.fst : ((Fin n → Y) × (ℕ → Y)) → _))
  · simpa [append,h,Function.comp_def] using (measurable_pi_apply (i-n)).comp
      (measurable_snd : Measurable (Prod.snd : ((Fin n → Y) × (ℕ → Y)) → _))

omit [MeasurableSpace Y] in
theorem append_split (n : ℕ) (w : ℕ → Y) : append n (split n w) = w := by
  funext i
  by_cases h : i<n
  · simp [append,split,observedPrefix,h]
  · simp [append,split,tail,h,Nat.add_sub_of_le (Nat.le_of_not_lt h)]

omit [MeasurableSpace Y] in
theorem split_append (n : ℕ) (x : (Fin n → Y) × (ℕ → Y)) : split n (append n x) = x := by
  apply Prod.ext
  · funext i
    simp [split,observedPrefix,append,i.isLt]
  · funext i
    have hh : ¬n+i<n := by omega
    simp [split,tail,append,hh]

theorem split_law (μ : Measure Y) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (split n) (Measure.infinitePi (fun _ : ℕ => μ))
      ((Measure.pi (fun _ : Fin n => μ)).prod (Measure.infinitePi (fun _ : ℕ => μ))) := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let S : Set ℕ := {j | j<n}
  let U : Set ℕ := {j | n≤j}
  have hdis : Disjoint S U := by
    rw [Set.disjoint_left]
    exact fun j hj hjs => Nat.not_lt.mpr hjs hj
  have hI : iIndepFun (fun j (w : ℕ → Y) => w j) P :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have h := iIndepFun.indepFun_set S U hdis hI (fun j => measurable_pi_apply j)
  let f (w : S → Y) (j : Fin n) := w ⟨j,j.isLt⟩
  let g (w : U → Y) (j : ℕ) := w ⟨n+j,by change n≤n+j; omega⟩
  have mf : Measurable f := Measurable.of_eval (fun j => measurable_pi_apply (⟨j,j.isLt⟩:S))
  have mg : Measurable g := Measurable.of_eval
    (fun j => measurable_pi_apply (⟨n+j,by change n≤n+j; omega⟩:U))
  have hprod : IndepFun (observedPrefix n) (tail n) P := h.comp mf mg
  have mf' : Measurable (observedPrefix (Y:=Y) n) :=
    Measurable.of_eval (fun i : Fin n => measurable_pi_apply (i:ℕ))
  have mg' : Measurable (tail (Y:=Y) n) := Measurable.of_eval (fun j => measurable_pi_apply (n+j))
  have hi' := hI.precomp (g := fun j => n+j) (fun _ _ => Nat.add_left_cancel)
  have htail : P.map (tail n) = P := by
    change P.map (fun w j => w (n+j)) = P
    rw [hi'.map_fun_eq_infinitePi_map (fun j => measurable_pi_apply (n+j))]
    simp only [P,Measure.infinitePi_map_eval]
  refine ⟨split_measurable _,?_⟩
  change P.map (fun w => (observedPrefix n w,tail n w)) = _
  rw [hprod.map_prod_eq_prod_map_map mf'.aemeasurable mg'.aemeasurable,
    (observedPrefix_law μ n).map_eq,htail]

/-- Adding a fresh iid null suffix to a finite-word density is exactly the
corresponding lifted density relative to the infinite null word. -/
theorem append_law (μ : Measure Y) [IsProbabilityMeasure μ] (n : ℕ)
    (v : (Fin n → Y) → ℝ≥0∞) (mv : Measurable v) :
    ((((Measure.pi (fun _ : Fin n => μ)).withDensity v).prod
      (Measure.infinitePi (fun _ : ℕ => μ))).map (append n)) =
      (Measure.infinitePi (fun _ : ℕ => μ)).withDensity (v ∘ observedPrefix n) := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let M := Measure.pi (fun _ : Fin n => μ)
  let f (z : (Fin n → Y) × (ℕ → Y)) := v z.1
  have mf : Measurable f := mv.comp measurable_fst
  have he := RareDensityLift.map_density_comp (split_law μ n) f mf
  change ((P.withDensity (v ∘ observedPrefix n)).map (split n)) = (M.prod P).withDensity f at he
  have e : (M.prod P).withDensity f = (M.withDensity v).prod P := by
    exact (prod_withDensity_left mv).symm
  rw [e] at he
  rw [← he,Measure.map_map (append_measurable n) (split_measurable n)]
  have eq : append (Y:=Y) n ∘ split n = id := funext (append_split n)
  rw [eq,Measure.map_id]
end RareAncillaryPadding
