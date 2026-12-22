module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.FunProp

@[expose] public section

open MeasureTheory ProbabilityTheory Set
namespace ExcursionFreshEvolution

/-- Adjoining an independent input preserves independence from the fresh coordinate. -/
theorem fresh_product_map
    {Ω Ξ S R T : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace S] [MeasurableSpace R] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    {H : Ω → S} {a : Ω → R} (hH : Measurable H) (ha : Measurable a)
    (hi : IndepFun H a μ) {f : S × Ξ → T} (hf : Measurable f) :
    Measure.map (fun z : Ω × Ξ => (f (H z.1,z.2),a z.1)) (μ.prod ν) =
      (Measure.map (fun z : Ω × Ξ => f (H z.1,z.2)) (μ.prod ν)).prod (μ.map a) := by
  let G : Ω × Ξ → (S × Ξ) × R := fun z => ((H z.1,z.2),a z.1)
  have hG : Measurable G :=
    ((hH.comp measurable_fst).prodMk measurable_snd).prodMk (ha.comp measurable_fst)
  have hpair := hi.map_prod_eq_prod_map_map hH.aemeasurable ha.aemeasurable
  have hg : (μ.prod ν).map G = ((μ.map H).prod ν).prod (μ.map a) := by
    apply Measure.ext_prod₃'
    intro B C D hB hC hD
    rw [Measure.map_apply hG ((hB.prod hC).prod hD)]
    have hpre : G ⁻¹' ((B ×ˢ C) ×ˢ D) = (H ⁻¹' B ∩ a ⁻¹' D) ×ˢ C := by
      ext z
      simp only [mem_preimage, mem_prod, mem_inter_iff, G]
      tauto
    have hp := congrArg (fun σ : Measure (S × R) => σ (B ×ˢ D)) hpair
    rw [Measure.map_apply (hH.prodMk ha) (hB.prod hD), Measure.prod_prod] at hp
    change μ (H ⁻¹' B ∩ a ⁻¹' D) = _ at hp
    simp only [hpre, Measure.prod_prod, hp]
    ac_rfl
  let P : (S × Ξ) × R → T × R := Prod.map f id
  have hP : Measurable P := (hf.comp measurable_fst).prodMk measurable_snd
  change (μ.prod ν).map (P ∘ G) = _
  rw [← Measure.map_map hP hG, hg]
  have he : Measure.map (fun z : Ω × Ξ => f (H z.1,z.2)) (μ.prod ν) =
      Measure.map f ((μ.map H).prod ν) := by
    change Measure.map (f ∘ Prod.map H id) (μ.prod ν) = _
    have hm : Measurable (Prod.map H (id : Ξ → Ξ)) :=
      (hH.comp measurable_fst).prodMk measurable_snd
    rw [← Measure.map_map hf hm,
      ← Measure.map_prod_map μ ν hH measurable_id, Measure.map_id]
  rw [he]
  have hp := Measure.map_prod_map ((μ.map H).prod ν) (μ.map a) hf (measurable_id (α := R))
  simpa only [P, Measure.map_id] using hp.symm

def evolve {S R : Type*} (F : S → R → S) (a : ℕ → R) (s : S) : ℕ → S
  | 0 => s
  | n+1 => F (evolve F a s n) (a n)

theorem evolve_congr {S R : Type*} (F : S → R → S) (a b : ℕ → R) (s : S)
    (n : ℕ) (h : ∀ i < n, a i = b i) :
    evolve F a s n = evolve F b s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evolve, evolve, ih (fun i hi => h i (hi.trans (Nat.lt_succ_self _))),
      h n (Nat.lt_succ_self n)]

theorem measurable_evolve {Ξ S R : Type*} [MeasurableSpace Ξ] [MeasurableSpace S]
    [MeasurableSpace R] (F : S → R → S) (hF : Measurable (fun z : S × R => F z.1 z.2))
    (a : ℕ → Ξ → R) (ha : ∀ j, Measurable (a j)) (s : Ξ → S) (hs : Measurable s)
    (n : ℕ) : Measurable (fun z => evolve F (fun j => a j z) (s z) n) := by
  induction n with
  | zero => exact hs
  | succ n ih => exact hF.comp (ih.prodMk (ha n))

/-- A fresh iid driving sequence preserves the invariant joint law of the paired state. -/
theorem evolve_invariant
    {Ω Ξ S R : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace S] [MeasurableSpace R]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (F : S → R → S) (hF : Measurable (fun z : S × R => F z.1 z.2))
    (a : ℕ → Ω → R) (ha : ∀ j, Measurable (a j)) (hi : iIndepFun a μ)
    (hd : ∀ j, μ.map (a j) = μ.map (a 0))
    (s : Ξ → S) (hs : Measurable s) (r₀ : R)
    (hsInv : Measure.map (fun z : S × R => F z.1 z.2)
      ((ν.map s).prod (μ.map (a 0))) = ν.map s) (n : ℕ) :
    Measure.map (fun z : Ω × Ξ => evolve F (fun j => a j z.1) (s z.2) n)
      (μ.prod ν) = ν.map s := by
  induction n with
  | zero =>
    change Measure.map (s ∘ Prod.snd) (μ.prod ν) = _
    rw [← Measure.map_map hs measurable_snd, measurePreserving_snd.map_eq]
  | succ n ih =>
    let I : Set ℕ := Iio n
    let J : Set ℕ := {n}
    let H : Ω → (I → R) := fun w i => a i.val w
    let j₀ : J := ⟨n,by simp [J]⟩
    have hdis : Disjoint I J := by simp [I,J, Set.disjoint_singleton_right]
    have hI : Measurable H := Measurable.of_eval (fun j => ha j.val)
    have haInd : IndepFun H (a n) μ :=
      (hi.indepFun_set I J hdis ha).comp measurable_id (measurable_pi_apply j₀)
    let ext (u : I → R) (j : ℕ) : R := if h : j < n then u ⟨j,h⟩ else r₀
    have he (j : ℕ) : Measurable (fun z : (I → R) × Ξ => ext z.1 j) := by
      by_cases h : j < n
      · simp only [ext,h,dite_eq_left]
        exact (measurable_pi_apply (⟨j,h⟩ : I)).comp measurable_fst
      · simp only [ext,h]
        exact measurable_const
    let f : (I → R) × Ξ → S := fun z => evolve F (ext z.1) (s z.2) n
    have hf : Measurable f :=
      measurable_evolve F hF _ he _ (hs.comp measurable_snd) n
    have heq : ∀ z : Ω × Ξ, f (H z.1,z.2) = evolve F (fun j => a j z.1) (s z.2) n := by
      intro z
      apply evolve_congr
      intro j hj
      simp [ext,H,hj]
    have hfresh := fresh_product_map μ ν hI (ha n) haInd hf
    simp_rw [heq] at hfresh
    have hmeas : Measurable (fun z : Ω × Ξ =>
        (evolve F (fun j => a j z.1) (s z.2) n,a n z.1)) :=
      (measurable_evolve F hF _ (fun j => (ha j).comp measurable_fst) _
        (hs.comp measurable_snd) n).prodMk ((ha n).comp measurable_fst)
    change Measure.map ((fun z : S × R => F z.1 z.2) ∘
      (fun z : Ω × Ξ => (evolve F (fun j => a j z.1) (s z.2) n, a n z.1))) (μ.prod ν) = _
    rw [← Measure.map_map hF hmeas, hfresh, ih, hd n, hsInv]

end ExcursionFreshEvolution
