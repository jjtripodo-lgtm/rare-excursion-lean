module

public import RareActualRawAttempts
public import RareAttemptSplitBudget

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace RareRawPathLaw
open RareAdaptiveAttempts

theorem active_snoc {n : ℕ} (s : Bool) (b : Fin n → Bool) (v : Bool) :
    active s (Fin.snoc b v) = v := by
  simp only [active, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
  change Fin.snoc (α := fun _ : Fin (n+1) => Bool) b v (Fin.last n) = v
  simp

theorem origin_snoc {n : ℕ} (s : Bool) (b : Fin n → Bool) (v : Bool) :
    origin s (n+1) (Fin.snoc b v) = if v then if active s b then origin s n b else n else 0 := by
  simp [origin, Fin.snoc_last, Fin.snoc_castSucc]

variable {Ω : Type*}

/-- If the background-start draw is rare at the current edge, its origin
is an actual past attempt and all continuation coins since that attempt
have actually continued. -/
theorem past_true_marks (coin : ℕ × (Bool × ℕ) → Ω → Bool) (ω : Ω) (n : ℕ)
    (ha : active false (draw coin (markSelect false) ω n) = true) :
    let k := origin false n (draw coin (markSelect false) ω n)
    k < n ∧ coin (k,(false,0)) ω = true ∧
      (∀ j : ℕ, k<j → j<n → coin (j,(true,k)) ω = true) := by
  induction n with
  | zero => simp [active] at ha
  | succ n ih =>
    let past := draw coin (markSelect false) ω n
    let v := coin (n, markSelect false n past) ω
    change active false (Fin.snoc past v) = true at ha
    rw [active_snoc] at ha
    have hor : origin false (n+1) (draw coin (markSelect false) ω (n+1)) =
        (if v then if active false past then origin false n past else n else 0) := origin_snoc false past v
    dsimp only
    rw [hor]
    by_cases h : active false past = true
    · have hI := ih h
      dsimp only at hI
      simp only [ha,h,↓reduceIte]
      refine ⟨hI.1.trans (Nat.lt_succ_self _), hI.2.1, ?_⟩
      intro j hkj hjn
      by_cases hj : j=n
      · subst j
        simpa only [v,markSelect,h,↓reduceIte] using ha
      · exact hI.2.2 j hkj (by omega)
    · have hF : active false past = false := Bool.eq_false_iff.mpr h
      simp only [ha,hF,Bool.false_eq_true,↓reduceIte]
      refine ⟨Nat.lt_succ_self _, ?_, ?_⟩
      · simpa only [v,markSelect,hF,Bool.false_eq_true,↓reduceIte] using ha
      · intro j hj hjn
        omega

/-- For cap D≥1 the (D+1)-st rare frame is disallowed: physically this replaces
the continuation at origin+D by false and forces a background frame. -/
def capCoin (D : ℕ) (coin : ℕ × (Bool × ℕ) → Ω → Bool)
    (k : ℕ × (Bool × ℕ)) (ω : Ω) : Bool :=
  if k.2.1 = true ∧ D ≤ k.1-k.2.2 then false else coin k ω

/-- Direct coupling under actual marked coins, with no conditioning on labels
or accepted starts: if no attempted origin could produce >D rare frames,
the entire capped and uncapped raw state path is literally identical. -/
theorem cap_draw_agrees (D : ℕ) (_hD : 0 < D)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (ω : Ω) (n : ℕ)
    (hbad : ¬ ∃ k<n, coin (k,(false,0)) ω = true ∧
      ∀ j<D, coin (k+j+1,(true,k)) ω = true) :
    draw (capCoin D coin) (markSelect false) ω n =
      draw coin (markSelect false) ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hshort : ¬ ∃ k<n, coin (k,(false,0)) ω = true ∧
      ∀ j<D, coin (k+j+1,(true,k)) ω = true := by
      rintro ⟨k,hk,hh⟩
      exact hbad ⟨k,hk.trans (Nat.lt_succ_self _),hh⟩
    rw [draw,draw,ih hshort]
    let past := draw coin (markSelect false) ω n
    have H : capCoin D coin (n, markSelect false n past) ω =
        coin (n, markSelect false n past) ω := by
      unfold capCoin
      split
      next hh =>
        have ha : active false past = true := hh.1
        let k := origin false n past
        have hsel : markSelect false n past = (true,k) := by simp [markSelect,ha,k]
        rw [hsel] at hh ⊢
        cases hm : coin (n,(true,k)) ω
        · rfl
        · exfalso
          have hu := past_true_marks coin ω n ha
          dsimp only at hu
          refine hbad ⟨k,hu.1.trans (Nat.lt_succ_self _),hu.2.1,?_⟩
          intro j hj
          by_cases he : k+j+1=n
          · simpa only [he] using hm
          · have hdn : D ≤ n-k := hh.2
            have hkn : k<n := hu.1
            have hj1 : k < k+j+1 := by omega
            have hj2 : k+j+1 < n := by omega
            exact hu.2.2 _ hj1 hj2
      next => rfl
    rw [H]

end RareRawPathLaw

namespace RareRawPathLaw
open RareRawRN RareAdaptiveAttempts RareAttemptBudget
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- True raw-law discrepancy from capping the geometric rare runs at D.
A rare excursion may be latent but no hidden state or start label is included
in the output law. Capped and uncapped samplers use identical innovations
and emission tapes. The initial state is background, as in Lemma 4 after
paying the already verified initialization discrepancy. -/
theorem geometric_raw_cap_cost
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    (coin : ℕ × (Bool × ℕ) → Ω → Bool) (mcoin : ∀ k, Measurable (coin k))
    (hi : iIndepFun coin ρ)
    (hm : ∀ k b, ρ (coin k ⁻¹' {b}) = transition a q k.2.1 b)
    (D n : ℕ) (hD : 0 < D) (S : Set (Word Y n)) (mS : MeasurableSet S) :
    |(rawWord (transition a q) μ ν n false).real S -
      (((ρ.prod (nullWord (μ.prod ν) n)).map (fun z =>
        render n (draw (capCoin D coin) (markSelect false) z.1 n) z.2))).real S|
      ≤ (n:ℝ)*a*q^D := by
  let W := nullWord (μ.prod ν) n
  let _ : IsProbabilityMeasure W := null_probability (μ.prod ν) n
  let st (k : ℕ) := coin (k,(false,0))
  let cont (k j : ℕ) := coin (k+j+1,(true,k))
  let B : Set Ω := {ω | ∃ k < n, st k ω=true ∧ ∀ j<D, cont k j ω=true}
  have hcon (k : ℕ) : iIndepFun (cont k) ρ :=
    hi.precomp (fun j j' he => by have H := congrArg Prod.fst he; simp only at H; omega)
  have hst (k : ℕ) : IndepFun (st k) (fun ω j => cont k j ω) ρ := by
    let P : Set (ℕ×(Bool×ℕ)) := {r | r.2.1=false}
    let Q : Set (ℕ×(Bool×ℕ)) := {r | r.2.1=true}
    have hPQ : Disjoint P Q := by
      rw [Set.disjoint_left]
      rintro ⟨i,s,r⟩ hp hq
      have a₁ : s=false := hp
      have a₂ : s=true := hq
      simp [a₁] at a₂
    have hin := iIndepFun.indepFun_set P Q hPQ hi mcoin
    let f : (P→Bool) → Bool := fun v => v ⟨(k,(false,0)),rfl⟩
    let g : (Q→Bool) → (ℕ→Bool) := fun v j => v ⟨(k+j+1,(true,k)),rfl⟩
    have mf : Measurable f := measurable_pi_apply _
    have mg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
    exact hin.comp mf mg
  have hcap := cap_actual_continuation_budget ρ st cont hcon hst (ENNReal.ofReal a)
    (ENNReal.ofReal q) (fun i => hm (i,(false,0)) true)
    (fun i j => hm (i+j+1,(true,i)) true) D (Finset.range n)
  have hB : ρ B ≤ (n:ℝ≥0∞)*ENNReal.ofReal a*(ENNReal.ofReal q)^D := by
    simpa only [B, Finset.mem_range, Finset.card_range] using hcap
  let Rend : (Fin n→Bool) × Word (Y×Y) n → Word Y n := fun z => render n z.1 z.2
  have mR : Measurable Rend := measurable_from_prod_countable_right (fun b => render_measurable n b)
  let X : Ω × Word (Y×Y) n → Word Y n := fun z =>
    render n (draw coin (markSelect false) z.1 n) z.2
  let X' : Ω × Word (Y×Y) n → Word Y n := fun z =>
    render n (draw (capCoin D coin) (markSelect false) z.1 n) z.2
  have mX : Measurable X :=
    mR.comp (((measurable_draw coin mcoin (markSelect false) n).comp measurable_fst).prodMk measurable_snd)
  have mc (k : ℕ×(Bool×ℕ)) : Measurable (capCoin D coin k) := by
    unfold capCoin
    split
    · exact measurable_const
    · exact mcoin k
  have mX' : Measurable X' :=
    mR.comp (((measurable_draw (capCoin D coin) mc (markSelect false) n).comp measurable_fst).prodMk measurable_snd)
  have H := observed_event_coupling (ρ.prod W) X X' mX mX' (Prod.fst ⁻¹' B) ?_ S mS
  · have hproj : (ρ.prod W).real (Prod.fst ⁻¹' B) = (ρ B).toReal := by
      rw [Measure.real, show Prod.fst ⁻¹' B = B ×ˢ (univ : Set (Word (Y×Y) n)) by ext; simp,
        Measure.prod_prod, measure_univ, mul_one]
    rw [hproj] at H
    have hb' := ENNReal.toReal_mono (by
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) (by simp)) hB
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hq] at hb'
    rw [← geometric_rawWord_attempt_renderer ρ μ ν a q coin mcoin hi hm n false]
    exact H.trans hb'
  · intro z hz
    have hab : ¬ ∃ k<n, coin (k,(false,0)) z.1 = true ∧
        ∀ j<D, coin (k+j+1,(true,k)) z.1 = true := hz
    exact congrArg (fun b => render n b z.2) (cap_draw_agrees D hD coin z.1 n hab).symm

end RareRawPathLaw
