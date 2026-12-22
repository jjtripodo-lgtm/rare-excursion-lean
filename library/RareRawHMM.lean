module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace RareRawHMM
variable {R : Type*} [Field R]
def step (a q r : R) (w : R × R) : R × R :=
 ((1-a)*w.1+(1-q)*w.2,r*(a*w.1+q*w.2))
def forward (a q : R) (w : R × R) (xs : List R) : R × R :=
 xs.foldl (fun w r => step a q r w) w
def hidden (a q : R) : List R → Bool → R
 | [], _ => 1
 | r :: rs, false => (1-a)*hidden a q rs false + a*r*hidden a q rs true
 | r :: rs, true => (1-q)*hidden a q rs false + q*r*hidden a q rs true
theorem raw_hidden_marginal (a q : R) (xs : List R) (w : R × R) :
 (forward a q w xs).1 + (forward a q w xs).2 =
 w.1*hidden a q xs false + w.2*hidden a q xs true := by
 induction xs generalizing w with
 | nil => simp [forward,hidden]
 | cons r rs ih =>
   change (forward a q (step a q r w) rs).1 + (forward a q (step a q r w) rs).2 = _
   rw [ih]
   simp only [step,hidden]
   ring
def odds (a q : R) (w : R × R) := (1-q)*w.2/((1-a)*w.1)
def parameter (a q : R) := (1-q)*a/(q*(1-a))
theorem forward_scale (a q r u v : R) (ha : a ≠ 1) (hu : u ≠ 0) :
 (step a q r (u,v)).1 = (1-a)*u*(1+odds a q (u,v)) := by
 have h : 1-a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
 unfold step odds
 field_simp
theorem odds_step (a q r u v : R) (ha : a ≠ 1) (hq : q ≠ 0)
 (hu : u ≠ 0) (hz : (1-a)*u+(1-q)*v ≠ 0) :
 odds a q (step a q r (u,v)) =
 (q*r)/(1-a)*(parameter a q+odds a q (u,v))/(1+odds a q (u,v)) := by
 have h : 1-a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
 have h' : 1+(1-q)*v/((1-a)*u) ≠ 0 := by
   intro hh
   apply hz
   field_simp at hh
   simpa using hh
 unfold odds parameter step
 field_simp [h', h, hq, hu, hz]
def stationary (a q : R) : R × R := ((1-q)/(1-q+a), a/(1-q+a))
theorem stationary_odds (a q : R) (ha : a ≠ 1) (hq : q ≠ 1)
    (hd : 1-q+a ≠ 0) :
    odds a q (stationary a q) = a/(1-a) := by
  have hn : 1-a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  have hm : 1-q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  unfold odds stationary
  field_simp [hn, hm, hd]
theorem terminal (a q u v : R) (ha : a ≠ 1) (hq : q ≠ 1) (hu : u ≠ 0) :
    u+v = u*(1+(1-a)*odds a q (u,v)/(1-q)) := by
  have hn : 1-a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  have hm : 1-q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  unfold odds
  field_simp [hn, hm, hu]
theorem stationary_mass (a q : R) (hd : 1-q+a ≠ 0) :
    step a q 1 (stationary a q) = stationary a q := by
  apply Prod.ext <;> simp only [step,stationary,one_mul]
  all_goals field_simp [hd]; ring

noncomputable def logIncrements (a q : ℝ) (w : ℝ × ℝ) (xs : List ℝ) : ℝ :=
 match xs with
 | [] => 0
 | r :: rs => Real.log (1 + odds a q w) + logIncrements a q (step a q r w) rs

theorem stepPos {a q r : ℝ} {w : ℝ × ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hr : 0 ≤ r) (hu : 0 < w.1) (hv : 0 ≤ w.2) :
    0 < (step a q r w).1 ∧ 0 ≤ (step a q r w).2 := by
  constructor
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ha1) hu)
      (mul_nonneg (sub_nonneg.mpr hq1.le) hv)
  · exact mul_nonneg hr (add_nonneg (mul_nonneg ha hu.le) (mul_nonneg hq hv))

theorem forwardPos {a q : ℝ} {xs : List ℝ} {w : ℝ × ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hr : ∀ r ∈ xs, 0 ≤ r) (hu : 0 < w.1) (hv : 0 ≤ w.2) :
    0 < (forward a q w xs).1 ∧ 0 ≤ (forward a q w xs).2 := by
  induction xs generalizing w with
  | nil => exact ⟨hu,hv⟩
  | cons r rs ih =>
    have hh := stepPos ha ha1 hq hq1 (hr r (by simp)) hu hv
    exact ih (fun z hz => hr z (by simp [hz])) hh.1 hh.2

theorem logFirst (a q : ℝ) (xs : List ℝ) (w : ℝ × ℝ)
    (ha : 0 ≤ a) (ha1 : a < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hr : ∀ r ∈ xs, 0 ≤ r) (hu : 0 < w.1) (hv : 0 ≤ w.2) :
    Real.log (forward a q w xs).1 = Real.log w.1 +
        (xs.length : ℝ)*Real.log (1-a) + logIncrements a q w xs := by
  induction xs generalizing w with
  | nil => simp [forward,logIncrements]
  | cons r rs ih =>
    have hh := stepPos ha ha1 hq hq1 (hr r (by simp)) hu hv
    have hp : 0 < 1-a := sub_pos.mpr ha1
    have ho : 0 ≤ odds a q w :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hv)
        (mul_nonneg hp.le hu.le)
    have h1 : 1 + odds a q w ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one ho)
    change Real.log (forward a q (step a q r w) rs).1 = _
    rw [ih (step a q r w) (fun z hz => hr z (by simp [hz])) hh.1 hh.2]
    rw [show (step a q r w).1 = (1-a)*w.1*(1+odds a q w) from
      forward_scale a q r w.1 w.2 (ne_of_lt ha1) (ne_of_gt hu)]
    rw [Real.log_mul (mul_ne_zero (ne_of_gt hp) (ne_of_gt hu)) h1,
      Real.log_mul (ne_of_gt hp) (ne_of_gt hu)]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, logIncrements]
    ring

/-- BRIDGE.md exact log likelihood of the observed record, with both endpoint terms. -/
theorem rawLogLikelihood (a q : ℝ) (xs : List ℝ)
    (ha : 0 ≤ a) (ha1 : a < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hr : ∀ r ∈ xs, 0 ≤ r) :
    let w := stationary a q
    let last := forward a q w xs
    Real.log (w.1*hidden a q xs false + w.2*hidden a q xs true) =
      Real.log ((1-q)/(1-q+a)) + (xs.length : ℝ)*Real.log (1-a) +
      logIncrements a q w xs + Real.log (1+(1-a)*odds a q last/(1-q)) := by
  dsimp only
  have hp : 0 < 1-q := sub_pos.mpr hq1
  have hd := add_pos_of_pos_of_nonneg hp ha
  have hu : 0 < (stationary a q).1 := div_pos hp hd
  have hv : 0 ≤ (stationary a q).2 := div_nonneg ha hd.le
  let w := stationary a q
  let f := forward a q w xs
  have hf : 0 < f.1 ∧ 0 ≤ f.2 := forwardPos ha ha1 hq hq1 hr hu hv
  have ho : 0 ≤ odds a q f :=
    div_nonneg (mul_nonneg hp.le hf.2) (mul_nonneg (sub_nonneg.mpr ha1.le) hf.1.le)
  have ht : 0 < 1+(1-a)*odds a q f/(1-q) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (mul_nonneg (sub_nonneg.mpr ha1.le) ho) hp.le)
  rw [← raw_hidden_marginal]
  change Real.log (f.1 + f.2) = _
  rw [terminal a q f.1 f.2 (ne_of_lt ha1) (ne_of_lt hq1) (ne_of_gt hf.1),
      Real.log_mul (ne_of_gt hf.1) (ne_of_gt ht), logFirst a q xs w ha ha1 hq hq1 hr hu hv]
  rfl

section FiniteAlphabet
variable {Y : Type*}

def wordNull (f₀ : Y → R) : List Y → R
  | [] => 1
  | y :: ys => f₀ y * wordNull f₀ ys

/-- Raw probability conditional on the current hidden state, summing both
successor states; no hidden labels are part of the observation. -/
def wordHMM (a q : R) (f₀ f₁ : Y → R) : List Y → Bool → R
  | [], _ => 1
  | y :: ys, false => (1-a)*f₀ y*wordHMM a q f₀ f₁ ys false +
                         a*f₁ y*wordHMM a q f₀ f₁ ys true
  | y :: ys, true => (1-q)*f₀ y*wordHMM a q f₀ f₁ ys false +
                         q*f₁ y*wordHMM a q f₀ f₁ ys true

theorem word_density (a q : R) (f₀ f₁ : Y → R) (ys : List Y)
    (h : ∀ y ∈ ys, f₀ y ≠ 0) (s : Bool) :
    wordHMM a q f₀ f₁ ys s =
      wordNull f₀ ys * hidden a q (ys.map fun y => f₁ y / f₀ y) s := by
  induction ys generalizing s with
  | nil => simp [wordHMM, wordNull, hidden]
  | cons y ys ih =>
    have hh : ∀ z ∈ ys, f₀ z ≠ 0 := fun z hz => h z (by simp [hz])
    have hy : f₀ y ≠ 0 := h y (by simp)
    cases s <;> simp only [wordHMM, wordNull, List.map_cons, hidden, ih hh] <;>
      field_simp [hy]

def observed (a q : R) (f₀ f₁ : Y → R) (ys : List Y) : R :=
  let w := stationary a q
  w.1 * wordHMM a q f₀ f₁ ys false + w.2 * wordHMM a q f₀ f₁ ys true

theorem observed_density (a q : R) (f₀ f₁ : Y → R) (ys : List Y)
    (h : ∀ y ∈ ys, f₀ y ≠ 0) :
    let w := stationary a q
    let xs := ys.map fun y => f₁ y / f₀ y
    observed a q f₀ f₁ ys = wordNull f₀ ys *
      ((forward a q w xs).1 + (forward a q w xs).2) := by
  dsimp only [observed]
  rw [word_density a q f₀ f₁ ys h, word_density a q f₀ f₁ ys h, raw_hidden_marginal]
  ring

theorem log_observed_ratio (a q : ℝ) (f₀ f₁ : Y → ℝ) (ys : List Y)
    (ha : 0 ≤ a) (ha1 : a < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (h₀ : ∀ y ∈ ys, 0 < f₀ y) (h₁ : ∀ y ∈ ys, 0 ≤ f₁ y) :
    let w := stationary a q
    let xs := ys.map fun y => f₁ y / f₀ y
    let last := forward a q w xs
    Real.log (wordNull f₀ ys / observed a q f₀ f₁ ys) =
      -(Real.log ((1-q)/(1-q+a)) + (ys.length : ℝ)*Real.log (1-a) +
      logIncrements a q w xs + Real.log (1+(1-a)*odds a q last/(1-q))) := by
  have hp : 0 < wordNull f₀ ys := by
    induction ys with
    | nil => exact zero_lt_one
    | cons y ys ih =>
      exact mul_pos (h₀ y (by simp)) (ih (fun z hz => h₀ z (by simp [hz]))
        (fun z hz => h₁ z (by simp [hz])))
  let w := stationary a q
  let xs := ys.map fun y => f₁ y / f₀ y
  let last := forward a q w xs
  rw [observed_density a q f₀ f₁ ys (fun y hy => ne_of_gt (h₀ y hy))]
  change Real.log (wordNull f₀ ys / (wordNull f₀ ys * (last.1 + last.2))) = _
  rw [div_mul_cancel_left₀ (ne_of_gt hp) (last.1 + last.2), Real.log_inv]
  dsimp [last]
  rw [raw_hidden_marginal]
  have hx : ∀ r ∈ xs, 0 ≤ r := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨y, hy, rfl⟩
    exact div_nonneg (h₁ y hy) (h₀ y hy).le
  simpa [xs,w,last] using congrArg Neg.neg (rawLogLikelihood a q xs ha ha1 hq hq1 hx)


/-- Finite reverse relative entropy on an explicitly enumerated record space. -/
noncomputable def weighted (f : Y → ℝ) (g : Y → ℝ) : List Y → ℝ
  | [] => 0
  | y :: ys => f y * g y + weighted f g ys

theorem weighted_eq_on (f g h : Y → ℝ) (ys : List Y)
    (hh : ∀ y ∈ ys, g y = h y) : weighted f g ys = weighted f h ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [weighted, hh y (by simp)]
    rw [ih (fun z hz => hh z (by simp [hz]))]

theorem weighted_split (f g h : Y → ℝ) (ys : List Y) (c : ℝ) :
    weighted f (fun y => -(c + g y + h y)) ys =
      -(c * weighted f (fun _ => 1) ys + weighted f g ys + weighted f h ys) := by
  induction ys with
  | nil => simp [weighted]
  | cons y ys ih => simp only [weighted,ih]; ring

theorem finite_reverse_entropy (a q : ℝ) (f₀ f₁ : Y → ℝ)
    (records : List (List Y)) (n : Nat)
    (ha : 0 ≤ a) (ha1 : a < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (h₀ : ∀ y, 0 < f₀ y) (h₁ : ∀ y, 0 ≤ f₁ y)
    (hlen : ∀ ys ∈ records, ys.length = n)
    (hnorm : weighted (wordNull f₀) (fun _ => 1) records = 1) :
    let c := Real.log ((1-q)/(1-q+a)) + (n : ℝ)*Real.log (1-a)
    let w := stationary a q
    let xs := fun ys : List Y => ys.map fun y => f₁ y / f₀ y
    weighted (wordNull f₀) (fun ys =>
      Real.log (wordNull f₀ ys / observed a q f₀ f₁ ys)) records =
      -(c + weighted (wordNull f₀) (fun ys => logIncrements a q w (xs ys)) records +
        weighted (wordNull f₀) (fun ys =>
          Real.log (1+(1-a)*odds a q (forward a q w (xs ys))/(1-q))) records) := by
  dsimp only
  rw [weighted_eq_on (wordNull f₀)
    (fun ys => Real.log (wordNull f₀ ys / observed a q f₀ f₁ ys))
    (fun ys => -(Real.log ((1-q)/(1-q+a)) + (n : ℝ)*Real.log (1-a) +
      logIncrements a q (stationary a q) (ys.map fun y => f₁ y / f₀ y) +
      Real.log (1+(1-a)*odds a q (forward a q (stationary a q)
        (ys.map fun y => f₁ y / f₀ y))/(1-q)))) records]
  · rw [weighted_split, hnorm, mul_one]
  · intro ys hy
    simpa [hlen ys hy] using log_observed_ratio a q f₀ f₁ ys ha ha1 hq hq1
      (fun y _ => h₀ y) (fun y _ => h₁ y)

def recordsN (letters : List Y) : Nat → List (List Y)
  | 0 => [[]]
  | n+1 => letters.flatMap (fun y => (recordsN letters n).map (List.cons y))

theorem weighted_append (f g : Y → ℝ) (xs ys : List Y) :
    weighted f g (xs ++ ys) = weighted f g xs + weighted f g ys := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih => simp only [List.cons_append, weighted, ih]; ring

theorem weighted_flatMap {Z : Type*} (f g : Y → ℝ) (hs : Z → List Y)
    (zs : List Z) :
    weighted f g (zs.flatMap hs) = weighted (fun z => weighted f g (hs z)) (fun _ => 1) zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [weighted, weighted_append, ih]

theorem norm_prefix (f : Y → ℝ) (y : Y) (xs : List (List Y)) :
    weighted (wordNull f) (fun _ => 1) (xs.map (List.cons y)) =
      f y * weighted (wordNull f) (fun _ => 1) xs := by
  induction xs with
  | nil => simp [weighted]
  | cons z zs ih =>
    simp only [List.map_cons, weighted, wordNull, ih]
    ring

theorem records_mass (f : Y → ℝ) (letters : List Y) (n : Nat)
    (hn : weighted f (fun _ => 1) letters = 1) :
    weighted (wordNull f) (fun _ => 1) (recordsN letters n) = 1 := by
  induction n with
  | zero => simp [recordsN, weighted, wordNull]
  | succ n ih =>
    simp only [recordsN, weighted_flatMap, norm_prefix, ih, mul_one]
    exact hn

theorem records_length (letters : List Y) (n : Nat) (ys : List Y)
    (hy : ys ∈ recordsN letters n) : ys.length = n := by
  induction n generalizing ys with
  | zero => simpa [recordsN] using hy
  | succ n ih =>
    rcases List.mem_flatMap.mp hy with ⟨y, _, hs⟩
    rcases List.mem_map.mp hs with ⟨zs, hz, rfl⟩
    simp [ih zs hz]

/-- Full-support finite alphabet reverse KL without a record-normalization premise. -/
theorem finite_reverse_entropy_records (a q : ℝ) (f₀ f₁ : Y → ℝ)
    (letters : List Y) (n : Nat)
    (ha : 0 ≤ a) (ha1 : a < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (h₀ : ∀ y, 0 < f₀ y) (h₁ : ∀ y, 0 ≤ f₁ y)
    (hn : weighted f₀ (fun _ => 1) letters = 1) :
    let records := recordsN letters n
    let c := Real.log ((1-q)/(1-q+a)) + (n : ℝ)*Real.log (1-a)
    let w := stationary a q
    let xs := fun ys : List Y => ys.map fun y => f₁ y / f₀ y
    weighted (wordNull f₀) (fun ys =>
      Real.log (wordNull f₀ ys / observed a q f₀ f₁ ys)) records =
      -(c + weighted (wordNull f₀) (fun ys => logIncrements a q w (xs ys)) records +
        weighted (wordNull f₀) (fun ys =>
          Real.log (1+(1-a)*odds a q (forward a q w (xs ys))/(1-q))) records) :=
  finite_reverse_entropy a q f₀ f₁ (recordsN letters n) n ha ha1 hq hq1 h₀ h₁
    (records_length letters n) (records_mass f₀ letters n hn)
end FiniteAlphabet
end RareRawHMM
