module

public import RareRawRN
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators
namespace RareRawPathLaw
open RareRawRN
universe u
variable {Y : Type u} [MeasurableSpace Y]

noncomputable def endpoint (p : Bool → Bool → ℝ≥0∞) : (n : ℕ) → Bool → (Fin n → Bool) → ℝ≥0∞
  | 0, _, _ => 1
  | n+1, s, b => p s (b 0) * endpoint p n (b 0) (fun i => b i.succ)

noncomputable def emission (μ ν : Measure Y) : (n : ℕ) → (Fin n → Bool) → Measure (Word Y n)
  | 0, _ => Measure.dirac PUnit.unit
  | n+1, b => (cond (b 0) ν μ).prod (emission μ ν n (fun i => b i.succ))

instance emitProb (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) (b : Fin n → Bool) : IsProbabilityMeasure (emission μ ν n b) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac (PUnit.unit : PUnit.{u+1})))
  | succ n ih =>
    have : IsProbabilityMeasure (cond (b 0) ν μ) := by cases b 0 <;> simp [cond] <;> infer_instance
    have := ih (fun i => b i.succ)
    exact inferInstanceAs (IsProbabilityMeasure ((cond (b 0) ν μ).prod
      (emission μ ν n (fun i => b i.succ))))

private theorem sum_emit_row (p : Bool → Bool → ℝ≥0∞) (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hp : ∀ s b, p s b ≠ ∞)
    (n : ℕ) (s b : Bool) :
    p s b • (cond b ν μ).prod
      (Measure.sum (fun r : Fin n → Bool => endpoint p n b r • emission μ ν n r)) =
    Measure.sum (fun r : Fin n → Bool =>
      (p s b * endpoint p n b r) • (cond b ν μ).prod (emission μ ν n r)) := by
  have fin (n : ℕ) (s : Bool) (r : Fin n → Bool) : endpoint p n s r ≠ ⊤ := by
    induction n generalizing s with
    | zero => simp [endpoint]
    | succ n ih =>
      exact ENNReal.mul_ne_top (hp _ _) (ih _ _)
  let _ (r : Fin n → Bool) : IsFiniteMeasure (endpoint p n b r • emission μ ν n r) :=
    Measure.smul_finite _ (fin n b r)
  rw [Measure.prod_sum_right]
  simp_rw [Measure.prod_smul_right]
  ext S hS
  simp only [smul_apply, Measure.sum_apply _ hS, smul_eq_mul]
  simp only [← ENNReal.tsum_mul_left, mul_assoc]

/-- Exact finite hidden-path mixture of the original raw law. The equality is
on observation records, with every latent path summed out. -/
theorem rawWord_eq_path_mixture (p : Bool → Bool → ℝ≥0∞) (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hp : ∀ s b, p s b ≠ ∞)
    (n : ℕ) (s : Bool) :
    rawWord p μ ν n s =
      Measure.sum (fun b : Fin n → Bool => endpoint p n s b • emission μ ν n b) := by
  induction n generalizing s with
  | zero =>
    change Measure.dirac PUnit.unit = Measure.sum (fun _ : Fin 0 → Bool => (1:ℝ≥0∞) • Measure.dirac PUnit.unit)
    simp
  | succ n ih =>
    let equ : Bool × (Fin n → Bool) ≃ (Fin (n+1) → Bool) := Fin.consEquiv (fun _ => Bool)
    rw [← Measure.sum_comp_equiv equ]
    change _ = Measure.sum (fun r : Bool × (Fin n → Bool) => endpoint p (n+1) s (Fin.cons r.1 r.2) •
      emission μ ν (n+1) (Fin.cons r.1 r.2))
    rw [← Measure.sum_sum (fun (b : Bool) (r : Fin n → Bool) => endpoint p (n+1) s (Fin.cons b r) •
      emission μ ν (n+1) (Fin.cons b r)), Measure.sum_bool]
    simp only [endpoint, emission, Fin.cons_zero, Fin.cons_succ]
    change p s false • μ.prod (rawWord p μ ν n false) +
      p s true • ν.prod (rawWord p μ ν n true) =
      Measure.sum (fun r : Fin n → Bool => (p s true * endpoint p n true r) • ν.prod (emission μ ν n r)) +
      Measure.sum (fun r : Fin n → Bool => (p s false * endpoint p n false r) • μ.prod (emission μ ν n r))
    have ht := sum_emit_row p μ ν hp n s true
    have hf := sum_emit_row p μ ν hp n s false
    simp only [Bool.cond_true] at ht
    simp only [Bool.cond_false] at hf
    rw [← ht, ← hf, ← ih true, ← ih false]
    exact add_comm _ _

end RareRawPathLaw


open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
namespace RareAdaptiveAttempts

variable {Ω K : Type*} [MeasurableSpace Ω]

/-- The first coordinate is physical time. The row selector may depend on the
entire past, e.g. the current excursion's start or a new-attempt row. -/
def draw (coin : (ℕ × K) → Ω → Bool) (select : ∀ n, (Fin n → Bool) → K)
    (ω : Ω) : (n : ℕ) → (Fin n → Bool)
  | 0 => Fin.elim0
  | n+1 => Fin.snoc (draw coin select ω n) (coin (n,select n (draw coin select ω n)) ω)

def key (select : ∀ n, (Fin n → Bool) → K) {n : ℕ} (b : Fin n → Bool) (i : Fin n) : ℕ × K :=
  (i, select i (fun j => b ⟨j,j.isLt.trans i.isLt⟩))

omit [MeasurableSpace Ω] in
theorem trace_iff (coin : (ℕ × K) → Ω → Bool) (select : ∀ n, (Fin n → Bool) → K)
    (ω : Ω) (n : ℕ) (b : Fin n → Bool) :
    draw coin select ω n = b ↔ ∀ i, coin (key select b i) ω = b i := by
  induction n with
  | zero =>
    constructor
    · exact fun _ i => Fin.elim0 i
    · exact fun _ => funext (fun i => Fin.elim0 i)
  | succ n ih =>
    let p (i : Fin n) := b i.castSucc
    have hk (i : Fin n) : key select b i.castSucc = key select p i := by rfl
    have hl : key select b (Fin.last n) = (n,select n p) := by rfl
    constructor
    · intro h i
      have hm (j : Fin n) : draw coin select ω n j = p j := by
        have H := congrFun h j.castSucc
        simpa only [draw,Fin.snoc_castSucc,p] using H
      have he := funext hm
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hl, ← he]
        simpa only [draw,Fin.snoc_last] using congrFun h (Fin.last n)
      · rw [hk]
        exact (ih p).1 he j
    · intro h
      have hprev : ∀ j : Fin n, coin (key select p j) ω = p j := by
        intro j
        rw [← hk]
        exact h j.castSucc
      have he := (ih p).2 hprev
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [draw,Fin.snoc_last,he,← hl] using h (Fin.last n)
      · simpa only [draw,Fin.snoc_castSucc] using congrFun he j

/-- The exact probability of every adaptive trace is the ordinary product
along its forced coins. Since time is the leading coordinate, the list of
queried keys along any fixed trace is injective. -/
theorem trace_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (coin : (ℕ × K) → Ω → Bool) (hi : iIndepFun coin μ)
    (select : ∀ n, (Fin n → Bool) → K) (n : ℕ) (b : Fin n → Bool) :
    μ {ω | draw coin select ω n = b} =
      ∏ i : Fin n, μ (coin (key select b i) ⁻¹' {b i}) := by
  have hinj : Function.Injective (key select b) := by
    intro i j h
    exact Fin.ext (congrArg Prod.fst h)
  have H := (hi.precomp hinj).measure_inter_preimage_eq_mul (Finset.univ : Finset (Fin n))
    (sets := fun i => {b i}) (fun i _ => measurableSet_singleton (b i))
  have he : {ω | draw coin select ω n = b} =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)), coin (key select b i) ⁻¹' {b i} := by
    ext ω
    simpa using trace_iff coin select ω n b
  rw [he]
  exact H

end RareAdaptiveAttempts

open RareAdaptiveAttempts
namespace RareRawPathLaw

def previous (s : Bool) {n : ℕ} (b : Fin n → Bool) (i : Fin n) : Bool :=
  if i.val = 0 then s else b ⟨i-1, (Nat.sub_le _ _).trans_lt i.isLt⟩

theorem endpoint_eq_product (p : Bool → Bool → ℝ≥0∞) (n : ℕ) (s : Bool)
    (b : Fin n → Bool) :
    endpoint p n s b = ∏ i : Fin n, p (previous s b i) (b i) := by
  induction n generalizing s with
  | zero => simp [endpoint]
  | succ n ih =>
    rw [endpoint, Fin.prod_univ_succ, ih]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      change p (previous (b 0) (fun j => b j.succ) i) (b i.succ) =
        p (previous s b i.succ) (b i.succ)
      congr 1
      by_cases h : i.val = 0
      · simp only [previous, h, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, Nat.add_sub_cancel]
        rfl
      · simp only [previous, h, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, Nat.add_sub_cancel]
        congr 1
        exact Fin.ext (show i.val-1+1 = i.val by omega)

end RareRawPathLaw


namespace RareAdaptiveAttempts
variable {Ω K : Type*} [MeasurableSpace Ω]

theorem measurable_draw (coin : (ℕ × K) → Ω → Bool) (mcoin : ∀ k, Measurable (coin k))
    (select : ∀ n, (Fin n→Bool)→K) (n : ℕ) : Measurable fun ω => draw coin select ω n := by
  refine measurable_to_countable' (fun b => ?_)
  have hE : (fun ω => draw coin select ω n) ⁻¹' ({b} : Set (Fin n→Bool)) =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)), coin (key select b i) ⁻¹' ({b i}:Set Bool) := by
    ext ω
    simpa using trace_iff coin select ω n b
  rw [hE]
  exact MeasurableSet.biInter (Finset.countable_toSet Finset.univ) (fun i _ =>
    (mcoin (key select b i)) (measurableSet_singleton (b i)))
end RareAdaptiveAttempts

namespace RareRawPathLaw
open RareRawRN RareAdaptiveAttempts
universe u
variable {Y : Type u} [MeasurableSpace Y]

/-- Independent tapes contain potential background and rare emissions at
each site; the selected tape at a site is despatched to the raw observer. -/
def render : (n : ℕ) → (Fin n → Bool) → Word (Y×Y) n → Word Y n
  | 0, _, _ => PUnit.unit
  | n+1, b, (x,xs) => (cond (b 0) x.2 x.1, render n (fun i => b i.succ) xs)

theorem render_measurable (n : ℕ) (b : Fin n → Bool) : Measurable (render (Y := Y) n b) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hm : Measurable (fun x : Y×Y => cond (b 0) x.2 x.1) := by
      cases b 0
      · exact measurable_fst
      · exact measurable_snd
    exact (hm.comp measurable_fst).prodMk ((ih (fun i => b i.succ)).comp measurable_snd)

theorem render_map (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) (b : Fin n → Bool) :
    Measure.map (render n b) (nullWord (μ.prod ν) n) = emission μ ν n b := by
  induction n with
  | zero =>
    change Measure.map (fun _ : PUnit.{u+1} => (PUnit.unit : PUnit.{u+1}))
      (Measure.dirac (PUnit.unit : PUnit.{u+1})) = Measure.dirac PUnit.unit
    simp
  | succ n ih =>
    let h : Y×Y → Y := fun x => cond (b 0) x.2 x.1
    have mh : Measurable h := by
      dsimp [h]
      cases b 0
      · exact measurable_fst
      · exact measurable_snd
    have mh' : Measure.map h (μ.prod ν) = cond (b 0) ν μ := by
      dsimp [h]
      cases b 0
      · exact (measurePreserving_fst (μ := μ) (ν := ν)).map_eq
      · exact (measurePreserving_snd (μ := μ) (ν := ν)).map_eq
    change Measure.map (Prod.map h (render n (fun i => b i.succ)))
      ((μ.prod ν).prod (nullWord (μ.prod ν) n)) =
      (cond (b 0) ν μ).prod (emission μ ν n (fun i => b i.succ))
    rw [← Measure.map_prod_map _ _ mh (render_measurable _ _), mh', ih]

/-- Exact observed law of an adaptive attempted-start/continuation-coin
renderer. Given a starting hidden state, selecting the next attempt versus
one of the active excursion's continuation rows is allowed to depend on
the entire past. The only constraints are that the leading key coordinate
is the physical time (no repeat query) and the current-state Bernoulli
marginals are those of the given transition. -/
theorem rawWord_eq_adaptive_attempts {Ω K : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (p : Bool → Bool → ℝ≥0∞) (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hp : ∀ s b, p s b ≠ ∞)
    (coin : ℕ × K → Ω → Bool) (mcoin : ∀ k, Measurable (coin k)) (hi : iIndepFun coin ρ)
    (select : ∀ n, (Fin n → Bool) → K)
    (n : ℕ) (s : Bool)
    (hrow : ∀ (b : Fin n → Bool) (i : Fin n),
       ρ (coin (key select b i) ⁻¹' {b i}) = p (previous s b i) (b i)) :
    (ρ.prod (nullWord (μ.prod ν) n)).map (fun z => render n (draw coin select z.1 n) z.2) =
      rawWord p μ ν n s := by
  let F (ω : Ω) := draw coin select ω n
  have mF : Measurable F := measurable_draw coin mcoin select n
  have hpath : Measure.map F ρ =
      Measure.sum (fun b : Fin n → Bool => endpoint p n s b • Measure.dirac b) := by
    apply Measure.ext_of_singleton
    intro b
    rw [Measure.map_apply mF (measurableSet_singleton _), Measure.sum_smul_dirac_singleton]
    change ρ {ω | draw coin select ω n = b} = _
    rw [trace_probability ρ coin hi select n b, endpoint_eq_product]
    exact Finset.prod_congr rfl (fun i _ => hrow b i)
  let R : (Fin n→Bool) × Word (Y×Y) n → Word Y n := fun z => render n z.1 z.2
  have mR : Measurable R := measurable_from_prod_countable_right (fun b => render_measurable n b)
  let W := nullWord (μ.prod ν) n
  change ((ρ.prod W).map (R ∘ Prod.map F (id : Word (Y×Y) n → Word (Y×Y) n))) = _
  rw [← Measure.map_map mR (mF.prodMap measurable_id),
    ← Measure.map_prod_map _ _ mF measurable_id, Measure.map_id, hpath,
    Measure.prod_sum_left, Measure.map_sum mR.aemeasurable, rawWord_eq_path_mixture p μ ν hp n s]
  congr 1
  funext b
  rw [Measure.prod_smul_left, Measure.map_smul _ mR.aemeasurable]
  have he : (Measure.dirac b).prod W = Measure.map (Prod.mk b) W := Measure.dirac_prod b
  rw [he, Measure.map_map mR measurable_prodMk_left]
  exact congrArg ((endpoint p n s b) • ·) (render_map μ ν n b)

end RareRawPathLaw


namespace RareRawPathLaw
open RareRawRN RareAdaptiveAttempts

/-- Last state in a partial history, or the pre-record state at depth zero. -/
def active {n : ℕ} (s : Bool) (b : Fin n → Bool) : Bool :=
  if h : 0 < n then b ⟨n-1, by omega⟩ else s

/-- Origin of the current rare run if active. Case s=true denotes the
initial ongoing visit, whose remaining geometric length uses independent
memoryless continuation coins beginning at site zero. -/
def origin (s : Bool) : (n : ℕ) → (Fin n→Bool) → ℕ
  | 0, _ => 0
  | n+1, b =>
    let pre : Fin n→Bool := fun i => b i.castSucc
    if b (Fin.last n) then (if active s pre then origin s n pre else n) else 0

def markSelect (s : Bool) (n : ℕ) (b : Fin n → Bool) : Bool × ℕ :=
  (active s b, if active s b then origin s n b else 0)

theorem select_state (s : Bool) {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    (key (markSelect s) b i).2.1 = previous s b i := by
  change (active s (fun j : Fin i.val => b ⟨j,j.isLt.trans i.isLt⟩)) = previous s b i
  by_cases h : i.val=0
  · simp [active,previous,h]
  · have hn := Nat.pos_of_ne_zero h
    simp [active,previous,h,hn]

/-- Exact attempted-start/mark representation of the original geometric raw
HMM conditional on the pre-record state. Start row (false,0) has probability
a; for a rare run accepted at site k, continuation row (true,k) has
probability q. All cells (time,row) are independent. The rare tapes are
independent of these innovations. No labels are part of the rendered output. -/
theorem geometric_rawWord_attempt_renderer {Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a q : ℝ)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (mcoin : ∀ k, Measurable (coin k))
    (hi : iIndepFun coin ρ)
    (hm : ∀ k b, ρ (coin k ⁻¹' {b}) = transition a q k.2.1 b)
    (n : ℕ) (s : Bool) :
    (ρ.prod (nullWord (μ.prod ν) n)).map (fun z =>
      render n (draw coin (markSelect s) z.1 n) z.2) =
      rawWord (transition a q) μ ν n s := by
  apply rawWord_eq_adaptive_attempts ρ (transition a q) μ ν
    (fun s b => by cases s <;> cases b <;> simp [transition]) coin mcoin hi (markSelect s) n s
  intro b i
  rw [hm, select_state]

/-- The actual stationary raw observation law differs from the background
initialization by at most the stationary rare occupancy. This proves the
first omitted-event budget in the manuscript without disclosing the bit. -/
theorem start_background_cost {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a q : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (n : ℕ) (S : Set (Word Y n)) :
    |(observedWord (transition a q) μ ν (stationary a q) n).real S-
       (rawWord (transition a q) μ ν n false).real S| ≤ a/(1-q+a) := by
  let p := transition a q
  let P0 := rawWord p μ ν n false
  let P1 := rawWord p μ ν n true
  have H0 : IsProbabilityMeasure P0 := raw_probability p μ ν (transition_normalized a q ha ha1 hq hq1.le) n false
  have H1 : IsProbabilityMeasure P1 := raw_probability p μ ν (transition_normalized a q ha ha1 hq hq1.le) n true
  let θ := a/(1-q+a)
  have hden : 0 < 1-q+a := by linarith
  have hθ : 0 ≤ θ := div_nonneg ha hden.le
  have hc : 0 ≤ (1-q)/(1-q+a) := div_nonneg (by linarith) hden.le
  have hsum : (1-q)/(1-q+a)+θ=1 := by
    dsimp [θ]
    rw [← add_div, div_self hden.ne']
  have h01 : (P0 S).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using (prob_le_one (μ := P0) (s := S)))
  have h11 : (P1 S).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using (prob_le_one (μ := P1) (s := S)))
  have hfit (s : Bool) : (stationary a q s) * (rawWord p μ ν n s) S ≠ ∞ := by
    cases s
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P0 _)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P1 _)
  change |(observedWord p μ ν (stationary a q) n S).toReal-(P0 S).toReal| ≤ θ
  rw [observedWord, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (hfit false) (hfit true), ENNReal.toReal_mul, ENNReal.toReal_mul]
  change |(ENNReal.ofReal ((1-q)/(1-q+a))).toReal * (P0 S).toReal +
    (ENNReal.ofReal θ).toReal * (P1 S).toReal - (P0 S).toReal| ≤ θ
  rw [ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hθ,
    show (1-q)/(1-q+a)=1-θ by linarith, show ∀ x y : ℝ, (1-θ)*x+θ*y-x=θ*(y-x) by intros; ring,
    abs_mul, abs_of_nonneg hθ]
  have hP : |(P1 S).toReal-(P0 S).toReal| ≤ 1 := abs_le.mpr
    ⟨by linarith [ENNReal.toReal_nonneg (a := P1 S)],
     by linarith [ENNReal.toReal_nonneg (a := P0 S)]⟩
  exact (mul_le_mul_of_nonneg_left hP hθ).trans_eq (mul_one _)

end RareRawPathLaw
