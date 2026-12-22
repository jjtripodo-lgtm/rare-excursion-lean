module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.Composition.CompNotation

/-!
# Rare hidden excursions: the compared statements

Eleven statements from the paper, written from Mathlib alone. Each part gives the definitions first
and one `...Statement` proposition per result; the theorems themselves are at the end of each part.

1. `matrix_coefficient`: the Lyapunov coefficient at the specified power/log scales (Theorem 1).
2. `renewal_law`: the singular term at every integer root, for every law (Theorem 6 and
   Corollary 7(a)). `renewal_size`: the size of that term (Corollary 7(b) and (c)).
   `example_law_exists`: the explicit law in part (c) satisfies the hypotheses.
3. `detection_regular`, `detection_critical`, `detection_heavy`: the limits of the hidden-burst
   experiment and of its least testing error (Theorem 3 and Corollary 4).
   `poisson_law_unique`: the bounded-test characterization of the Poisson limit determines its law.
4. `reverse_entropy_regular`, `reverse_entropy_critical`, `reverse_entropy_heavy`: the rates of
   reverse relative entropy (Theorem 5).
-/

@[expose] public section

section MatrixSection

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.Operator ENNReal NNReal Classical

/-! ### Products of random 2×2 matrices -/
namespace RareExcursionMatrixSpec

/-- The factor [1,s; s*a,a], where s=√t. -/
noncomputable def transfer (s a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 0 then (if j = 0 then 1 else s) else (if j = 0 then s*a else a)

/-- Time-ordered product of the first n matrix factors, with the last factor at the left. -/
noncomputable def product (s : ℝ) (A : ℕ → ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Nat.rec (motive := fun _ => Matrix (Fin 2) (Fin 2) ℝ) 1
    (fun i prev => transfer s (A i) * prev) n

/-- Normalized logarithm of the induced ℓ∞ operator norm (largest absolute row sum) of the actual
product. The Lyapunov exponent does not depend on the choice of matrix norm. -/
noncomputable def growth (s : ℝ) (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log ‖product s A n‖ / n
end RareExcursionMatrixSpec

namespace ExcursionActualRational
/-- Rational expression in the first b coordinates, written with rational constants,
addition, multiplication and inverses of 1 minus a coordinate. -/
inductive RationalPrefix (b : ℕ) : ((ℕ → ℝ) → ℝ) → Prop
  | rational (q : ℚ) : RationalPrefix b (fun _ => (q : ℝ))
  | coord {i : ℕ} (hi : i < b) : RationalPrefix b (fun m => m i)
  | invOneMinus {i : ℕ} (hi : i < b) : RationalPrefix b (fun m => (1-m i)⁻¹)
  | add {f g} : RationalPrefix b f → RationalPrefix b g → RationalPrefix b (fun m => f m+g m)
  | mul {f g} : RationalPrefix b f → RationalPrefix b g → RationalPrefix b (fun m => f m*g m)
end ExcursionActualRational

namespace RareExcursionMatrixSpec
universe u
open ExcursionActualRational

/-- m=ceil(κ)-1, so integer κ has a regular polynomial through κ-1. -/
noncomputable def degree (κ : ℝ) : ℕ := ⌈κ⌉₊ - 1

/-- κ is an integer precisely when it agrees with m+1 (for κ>0). -/
def integerRoot (κ : ℝ) : Prop := ((degree κ + 1 : ℕ) : ℝ) = κ

/-- Singular scale: t^κ, with an additional log(1/t) exactly at integer κ. -/
noncomputable def scale (κ t : ℝ) : ℝ :=
  if integerRoot κ then t^κ * Real.log t⁻¹ else t^κ

/-- Signed Mellin factor, or the alternating residue at an integer. -/
noncomputable def prefactor (κ : ℝ) : ℝ :=
  if integerRoot κ then (-1:ℝ)^degree κ else Real.pi / Real.sin (Real.pi*κ)

/-- Expectation of A^(j+1), indexed from zero. -/
noncomputable def moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) (j : ℕ) : ℝ := ∫ x, (A x)^(j+1) ∂μ

/-- Right-hand side of the regular expansion with sign-normalized rational coefficients. -/
noncomputable def polynomial (m : ℕ) (ell : ℕ → (ℕ → ℝ) → ℝ) (mom : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (-1:ℝ)^(j+2) * ell (j+1) mom * t^(j+1)

/-- The positive-length perpetuity, obtained by subtracting its empty product. -/
noncomputable def excursion {Ω : Type*} (A : ℕ → Ω → ℝ) (x : Ω) : ℝ :=
  (∑' j, ∏ i ∈ Finset.range j, A i x) - 1

/-- The finite difference is taken before taking expectations. -/
noncomputable def increment {Ω : Type*} (A : ℕ → Ω → ℝ) (κ : ℝ) (x : Ω) : ℝ :=
  (1+excursion A x)^κ - (excursion A x)^κ

/-- Original-law integrand of the tilted log mean, extended by zero at A=0. -/
noncomputable def logTilt {Ω : Type*} (A : ℕ → Ω → ℝ) (κ : ℝ) (x : Ω) : ℝ :=
  (A 0 x)^κ * Real.log (A 0 x)

/-- Law of log A after weighting by the κth moment. -/
noncomputable def tiltedLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Ω → ℝ) (κ : ℝ) : Measure ℝ :=
  Measure.map (fun a : ℝ≥0 => Real.log (a : ℝ))
    ((Measure.map (fun x => Real.toNNReal (A 0 x)) μ).withDensity
      (fun a : ℝ≥0 => ENNReal.ofReal ((a:ℝ)^κ)))

/-- Signed singular coefficient Δ²/(κ μ_tilt) times the prefactor, or zero for infinite mean. -/
noncomputable def coefficient {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Ω → ℝ) (κ : ℝ) : ℝ :=
  if Integrable (logTilt A κ) μ then prefactor κ*(∫ x, increment A κ x ∂μ)^2 /
    (κ * ∫ x, logTilt A κ x ∂μ) else 0

/-- Headline statement. The rational expressions are chosen before the law is specified.
For each fixed t the normalized true matrix-product log norm converges almost surely.
The same rate then obeys the singular expansion, including the zero coefficient at
infinite positive tilted mean. No common exceptional set over all t is asserted. -/
def MatrixCoefficientStatement : Prop :=
  ∀ (κ : ℝ) (_hk : 0 < κ), ∃ ell : ℕ → (ℕ → ℝ) → ℝ,
    (∀ j < degree κ, RationalPrefix (j+1) (ell (j+1))) ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
      (_hA : ∀ i, Measurable (A i)) (_hpos : ∀ i x, 0 ≤ A i x)
      (_hind : iIndepFun A μ) (_hiid : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
      (_hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
      (_hInt : Integrable (fun x => (A 0 x)^κ) μ)
      (_hroot : (∫ x, (A 0 x)^κ ∂μ) = 1)
      (_hna : ∀ c : ℝ, 0 < c →
        ¬ (∀ᵐ x ∂μ, 0 < A 0 x → Real.log (A 0 x) ∈ AddSubgroup.zmultiples c)),
    ∃ rate : ℝ → ℝ,
      (∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ x ∂μ,
        Tendsto (fun n => growth (Real.sqrt t) (fun i => A i x) n)
          atTop (𝓝 (rate t))) ∧
      (∀ j < degree κ, 0 < ell (j+1) (moments μ (A 0))) ∧
      Tendsto (fun t => (rate t - polynomial (degree κ) ell (moments μ (A 0)) t)/scale κ t)
        (𝓝[>] 0) (𝓝 (coefficient μ A κ)) ∧
      (coefficient μ A κ ≠ 0 ↔ Integrable (logTilt A κ) μ) ∧
      (Integrable (increment A κ) μ ∧ 0 < ∫ x, increment A κ x ∂μ) ∧
      (Integrable (logTilt A κ) μ → 0 < ∫ x, logTilt A κ x ∂μ) ∧
      (¬ Integrable (logTilt A κ) μ → (∫⁻ s, ENNReal.ofReal s ∂tiltedLaw μ A κ) = ⊤)
end RareExcursionMatrixSpec

namespace RareExcursionMatrixPublished
universe u

/-- Theorem 1. -/
theorem matrix_coefficient :
    RareExcursionMatrixSpec.MatrixCoefficientStatement.{u} := by sorry

end RareExcursionMatrixPublished

end MatrixSection

section RenewalSection

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.Operator ENNReal NNReal Classical

/-! ### Integer roots of arbitrary laws. The matrix product is the one of the previous part. -/

namespace RareExcursionRenewalSpec
universe u
open ExcursionActualRational
open RareExcursionMatrixSpec (growth moments polynomial)

/-- Product of the first j multipliers; the empty product is one. -/
noncomputable def Q {Ω : Type*} (A : ℕ → Ω → ℝ) (j : ℕ) (x : Ω) : ℝ :=
  ∏ i ∈ Finset.range j, A i x

/-- The perpetuity: the sum of all products of positive length. -/
noncomputable def excursion {Ω : Type*} (A : ℕ → Ω → ℝ) (x : Ω) : ℝ := (∑' j, Q A j x) - 1

/-- Mean increment of the k-th power, with the difference taken inside the expectation. -/
noncomputable def increment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Ω → ℝ) (k : ℕ) : ℝ :=
  ∫ x, ((1+excursion A x)^k - (excursion A x)^k) ∂μ

/-- Mean of Q_j^k on the event t*Q_j ≤ 1. When E A^k = 1 this is the probability that the walk with
steps log A, reweighted by A^k, is at most log(1/t) at time j. -/
noncomputable def visit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Ω → ℝ) (k : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  ∫ x, (if t * Q A j x ≤ 1 then (Q A j x)^k else 0) ∂μ

/-- The renewal function of that walk at log(1/t): its expected number of visits below that level,
time zero included. -/
noncomputable def renewal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Ω → ℝ) (k : ℕ) (t : ℝ) : ℝ := ∑' j, visit μ A k t j

/-- Renewal law at every integer root k=n+1. The multipliers are iid, nonnegative and not almost
surely one, with E A^k = 1. No finite logarithmic moment and no nonarithmetic condition is assumed.
The rational expressions are chosen before the law. The last line says that the remainder after the
regular polynomial is never of order t^k. -/
def RenewalLawStatement : Prop :=
  ∀ n : ℕ, ∃ ell : ℕ → (ℕ → ℝ) → ℝ,
    (∀ j < n, RationalPrefix (j+1) (ell (j+1))) ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
      (_hA : ∀ i, Measurable (A i)) (_hpos : ∀ i x, 0 ≤ A i x)
      (_hind : iIndepFun A μ) (_hiid : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ)
      (_hnot : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ)))
      (_hInt : Integrable (fun x => (A 0 x)^(n+1)) μ)
      (_hroot : (∫ x, (A 0 x)^(n+1) ∂μ) = 1),
    ∃ rate : ℝ → ℝ,
      (∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ x ∂μ,
        Tendsto (fun N => growth (Real.sqrt t) (fun i => A i x) N) atTop (𝓝 (rate t))) ∧
      (∀ j < n, 0 < ell (j+1) (moments μ (A 0))) ∧
      Integrable (fun x => (1+excursion A x)^(n+1) - (excursion A x)^(n+1)) μ ∧
      1 ≤ increment μ A (n+1) ∧
      (∀ t : ℝ, 0 < t → Summable (visit μ A (n+1) t)) ∧
      (∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
        |rate t - polynomial n ell (moments μ (A 0)) t -
          (-1:ℝ)^n * ((increment μ A (n+1))^2 / (n+1:ℕ)) * t^(n+1) * renewal μ A (n+1) t| ≤
            C * t^(n+1)) ∧
      Tendsto (renewal μ A (n+1)) (𝓝[>] 0) atTop ∧
      Tendsto (fun t => (-1:ℝ)^n * (rate t - polynomial n ell (moments μ (A 0)) t) / t^(n+1))
        (𝓝[>] 0) atTop

/-- Density x^(-1-k) (log x)^(-2), used on x > e. -/
noncomputable def tailDensity (k : ℕ) (x : ℝ) : ℝ := x^(-1-(k:ℝ)) * (Real.log x)^(-2:ℝ)

/-- Total mass of that density on (e,∞). -/
noncomputable def tailMass (k : ℕ) : ℝ := ∫ x in Ioi (Real.exp 1), tailDensity k x

/-- Weight of that part, chosen so that the mixture below has k-th moment one. -/
noncomputable def tailWeight (k : ℕ) : ℝ :=
  (1-(1/2:ℝ)^k) / ((tailMass k)⁻¹-(1/2:ℝ)^k)

/-- The explicit law: the normalized density with probability `tailWeight k`, otherwise the value
1/2. -/
noncomputable def exampleLaw (k : ℕ) : Measure ℝ :=
  ENNReal.ofReal (tailWeight k / tailMass k) •
    (volume.restrict (Ioi (Real.exp 1))).withDensity (fun x => ENNReal.ofReal (tailDensity k x)) +
  ENNReal.ofReal (1-tailWeight k) • Measure.dirac (1/2:ℝ)

/-- Hypotheses on the multipliers at the integer root k: iid, nonnegative, not almost surely one,
with E A^k = 1. No finite logarithmic moment and no nonarithmetic condition is assumed. -/
structure Multipliers {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Ω → ℝ) (k : ℕ) :
    Prop where
  measurable : ∀ i, Measurable (A i)
  nonneg : ∀ i x, 0 ≤ A i x
  indep : iIndepFun A μ
  same : ∀ i, Measure.map (A i) μ = Measure.map (A 0) μ
  nontrivial : ¬ (A 0 =ᵐ[μ] fun _ => (1 : ℝ))
  integrable : Integrable (fun x => (A 0 x)^k) μ
  root : (∫ x, (A 0 x)^k ∂μ) = 1

/-- Integrand of the mean of log A after reweighting by A^k. -/
noncomputable def logTilt {Ω : Type*} (A : ℕ → Ω → ℝ) (k : ℕ) (x : Ω) : ℝ :=
  (A 0 x)^k * Real.log (A 0 x)

/-- Size of the remainder at every integer root k=n+1, for every law. The rational expressions are
chosen before the law. With the regular polynomial P removed, the Lyapunov exponent divided by
t^k log(1/t) tends to (-1)^n increment²/(k E[A^k log A]) when that mean is finite, and to zero when
it is infinite. For the explicit law `exampleLaw k`, whose mean is infinite, the true scale is
t^k log(1/t)/log log(1/t), with a nonzero constant. -/
def RenewalSizeStatement : Prop :=
  ∀ n : ℕ, ∃ ell : ℕ → (ℕ → ℝ) → ℝ,
    (∀ j < n, RationalPrefix (j+1) (ell (j+1))) ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Ω → ℝ)
      (_h : Multipliers μ A (n+1)),
    ∃ rate : ℝ → ℝ,
      (∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ x ∂μ,
        Tendsto (fun N => growth (Real.sqrt t) (fun i => A i x) N) atTop (𝓝 (rate t))) ∧
      Integrable (fun x => (1+excursion A x)^(n+1) - (excursion A x)^(n+1)) μ ∧
      1 ≤ increment μ A (n+1) ∧
      (Integrable (logTilt A (n+1)) μ → 0 < ∫ x, logTilt A (n+1) x ∂μ) ∧
      Tendsto (fun t => (rate t - polynomial n ell (moments μ (A 0)) t) / (t^(n+1) * Real.log t⁻¹))
        (𝓝[>] 0) (𝓝 (if Integrable (logTilt A (n+1)) μ then
          (-1:ℝ)^n * (increment μ A (n+1))^2 / ((n+1:ℕ) * ∫ x, logTilt A (n+1) x ∂μ) else 0)) ∧
      (Measure.map (A 0) μ = exampleLaw (n+1) →
        ¬ Integrable (logTilt A (n+1)) μ ∧ 0 < tailWeight (n+1) / tailMass (n+1) ∧
        Tendsto (fun t => (rate t - polynomial n ell (moments μ (A 0)) t) /
            (t^(n+1) * (Real.log t⁻¹ / Real.log (Real.log t⁻¹)))) (𝓝[>] 0)
          (𝓝 ((-1:ℝ)^n * (increment μ A (n+1))^2 /
            ((n+1:ℕ) * (tailWeight (n+1) / tailMass (n+1))))))

/-- The explicit law is realised by multipliers satisfying every hypothesis, at every root. -/
def ExampleLawExistsStatement : Prop :=
  ∀ n : ℕ, ∃ (μ : Measure (ℕ → ℝ)) (A : ℕ → (ℕ → ℝ) → ℝ),
    IsProbabilityMeasure μ ∧ Multipliers μ A (n+1) ∧ Measure.map (A 0) μ = exampleLaw (n+1)
end RareExcursionRenewalSpec

namespace RareExcursionRenewalPublished
universe u

/-- Theorem 6 and Corollary 7(a). -/
theorem renewal_law : RareExcursionRenewalSpec.RenewalLawStatement.{u} := by sorry

/-- Corollary 7(b) and (c). -/
theorem renewal_size : RareExcursionRenewalSpec.RenewalSizeStatement.{u} := by sorry

/-- The law in Corollary 7(c) satisfies the hypotheses. -/
theorem example_law_exists : RareExcursionRenewalSpec.ExampleLawExistsStatement := by sorry

end RareExcursionRenewalPublished

end RenewalSection

section DetectorSection

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory

/-! ### Detection

The statement of the detection theorem: uniform two-way comparison of the
observed hidden-burst experiment with its Poisson or Gaussian limit, and the limiting
minimum testing error. -/
namespace RareExcursionDetectorSpec
universe u

/-! ### The observed experiment -/

/-- A record of n observations. -/
def Word (Y : Type u) : ℕ → Type u
  | 0 => PUnit.{u+1}
  | n+1 => Y × Word Y n

instance wordMeasurable {Y : Type u} [MeasurableSpace Y] : (n : ℕ) → MeasurableSpace (Word Y n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit.{u+1})
  | n+1 => @Prod.instMeasurableSpace Y (Word Y n) inferInstance (wordMeasurable n)

/-- Law of the next n observations given the current hidden state (true = burst), with the
hidden path summed out. Background observations have law μ and burst observations law ν. -/
noncomputable def conditionalLaw {Y : Type u} [MeasurableSpace Y]
    (p : Bool → Bool → ℝ≥0∞) (μ ν : Measure Y) : (n : ℕ) → Bool → Measure (Word Y n)
  | 0, _ => Measure.dirac PUnit.unit
  | n+1, s => p s false • μ.prod (conditionalLaw p μ ν n false) +
                   p s true • ν.prod (conditionalLaw p μ ν n true)

/-- Bursts are entered with probability a and persist with probability q. -/
noncomputable def transition (a q : ℝ) : Bool → Bool → ℝ≥0∞
  | false, false => ENNReal.ofReal (1-a)
  | false, true => ENNReal.ofReal a
  | true, false => ENNReal.ofReal (1-q)
  | true, true => ENNReal.ofReal q

/-- Stationary law of the hidden chain. -/
noncomputable def stationary (a q : ℝ) : Bool → ℝ≥0∞
  | false => ENNReal.ofReal ((1-q)/(1-q+a))
  | true => ENNReal.ofReal (a/(1-q+a))

/-- Read a record as a function of the time index. -/
def coordinate {Y : Type u} : (n : ℕ) → Word Y n → Fin n → Y
  | 0, _, i => i.elim0
  | n+1, w, i => Fin.cases (motive := fun _ => Y) w.1 (coordinate n w.2) i

/-- Law of N consecutive observations of the stationary hidden chain with entry probability h*a. -/
noncomputable def observationLaw {Y : Type u} [MeasurableSpace Y]
    (μ ν : Measure Y) (q a : ℝ) (N : ℕ) (h : ℝ) : Measure (Fin N → Y) :=
  (stationary (h*a) q false • conditionalLaw (transition (h*a) q) μ ν N false +
    stationary (h*a) q true • conditionalLaw (transition (h*a) q) μ ν N true).map (coordinate N)

/-! ### Comparison of experiments and testing error -/

/-- Total variation at most ε, stated on events. -/
def withinVariation {X : Type*} [MeasurableSpace X] (P Q : Measure X) (ε : ℝ) : Prop :=
  ∀ S, MeasurableSet S → |P.real S - Q.real S| ≤ ε

/-- Le Cam distance at most ε over the parameter set B: one Markov kernel in each direction,
neither depending on the parameter. -/
def withinLeCam {Θ X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P : Θ → Measure X) (Q : Θ → Measure Z) (B : Set Θ) (ε : ℝ) : Prop :=
  ∃ F : Kernel X Z, ∃ G : Kernel Z X, IsMarkovKernel F ∧ IsMarkovKernel G ∧
    ∀ t ∈ B, withinVariation (F ∘ₘ P t) (Q t) ε ∧ withinVariation (G ∘ₘ Q t) (P t) ε

/-- Least possible value, over randomized tests f, of the type-I error under Q plus the worst
type-II error over the alternatives P. -/
noncomputable def minimaxError {X Θ : Type*} [MeasurableSpace X]
    (Q : Measure X) (P : Θ → Measure X) : ℝ :=
  sInf {r | ∃ f : X → ℝ, (Measurable f ∧ ∀ x, f x ∈ Icc (0:ℝ) 1) ∧
    sSup (range fun t => (∫ x, f x ∂Q) + ∫ x, (1-f x) ∂(P t)) = r}

/-- Minimum testing error for n observations: pure background against every h in [b,c]. -/
noncomputable def testingError {Y : Type u} [MeasurableSpace Y]
    (μ ν : Measure Y) (q a : ℝ) (n : ℕ) (b c : ℝ) : ℝ :=
  minimaxError (Measure.pi (fun _ : Fin n => μ)) (fun t : Icc b c => observationLaw μ ν q a n t)

/-! ### Hypotheses and constants -/

/-- r is a version of the likelihood ratio dν/dμ. -/
def IsLikelihoodRatio {Y : Type u} [MeasurableSpace Y] (μ ν : Measure Y) (r : Y → ℝ) : Prop :=
  Measurable r ∧ (∀ y, 0 ≤ r y) ∧ μ.withDensity (fun y => ENNReal.ofReal (r y)) = ν

/-- The multiplier A = q r has moment root k, finite tilted log mean and nonarithmetic
logarithm on A > 0. -/
def MomentRoot {Y : Type u} [MeasurableSpace Y] (μ : Measure Y) (r : Y → ℝ) (q k : ℝ) : Prop :=
  Integrable (fun y => (q*r y)^k) μ ∧ (∫ y, (q*r y)^k ∂μ) = 1 ∧
  Integrable (fun y => (q*r y)^k*Real.log (q*r y)) μ ∧
  ∀ d : ℝ, 0 < d → ¬ ∀ᵐ y ∂μ, 0 < q*r y → Real.log (q*r y) ∈ AddSubgroup.zmultiples d

/-- The perpetuity X = A₁ + A₁A₂ + ⋯ on an iid background sequence. -/
noncomputable def perpetuity {Y : Type u} (r : Y → ℝ) (q : ℝ) (w : ℕ → Y) : ℝ :=
  (∑' j, ∏ i ∈ Finset.range j, q*r (w i)) - 1

/-- Δ = E[(1+X)^k - X^k], one expectation of a difference. -/
noncomputable def increment {Y : Type u} [MeasurableSpace Y] (μ : Measure Y) (r : Y → ℝ)
    (q k : ℝ) : ℝ :=
  ∫ w, ((1+perpetuity r q w)^k - (perpetuity r q w)^k) ∂Measure.infinitePi (fun _ : ℕ => μ)

/-- The tilted log mean E[A^k log A]. -/
noncomputable def tiltedMean {Y : Type u} [MeasurableSpace Y] (μ : Measure Y) (r : Y → ℝ)
    (q k : ℝ) : ℝ := ∫ y, (q*r y)^k*Real.log (q*r y) ∂μ

/-- Critical information c²Δ²/E[A² log A], with c = (1-q)/q. -/
noncomputable def criticalInformation {Y : Type u} [MeasurableSpace Y] (μ : Measure Y)
    (r : Y → ℝ) (q : ℝ) : ℝ := ((1-q)/q)^2*(increment μ r q 2)^2/tiltedMean μ r q 2

/-- Regular information Var(cX)(1+q)/(1-q); here E(cX) = 1. -/
noncomputable def regularInformation {Y : Type u} [MeasurableSpace Y] (μ : Measure Y)
    (r : Y → ℝ) (q : ℝ) : ℝ :=
  (∫ w, ((1-q)/q*perpetuity r q w - 1)^2 ∂Measure.infinitePi (fun _ : ℕ => μ))*((1+q)/(1-q))

/-! ### Statements -/

/-- n(a) observations at exposure n(a)ρ(a) → τ. -/
def Exposure (ρ : ℝ → ℝ) (n : ℝ → ℕ) (τ : ℝ) : Prop :=
  Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) (𝓝 τ)

/-- The testing error tends to 1 at vanishing exposure and to 0 at diverging exposure. -/
def SharpBoundary {Y : Type u} [MeasurableSpace Y] (μ ν : Measure Y) (q : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∀ (n : ℝ → ℕ) (b c : ℝ), 0 < b → b ≤ c →
    (Exposure ρ n 0 → Tendsto (fun a => testingError μ ν q a (n a) b c) (𝓝[>] (0:ℝ)) (𝓝 1)) ∧
    (Tendsto (fun a => (n a:ℝ)*ρ a) (𝓝[>] (0:ℝ)) atTop →
      Tendsto (fun a => testingError μ ν q a (n a) b c) (𝓝[>] (0:ℝ)) (𝓝 0))

/-- Limit N(h√(τI),1) with error 2Φ(-b√(τI)/2), and the two extreme exposures. -/
def GaussianLimit {Y : Type u} [MeasurableSpace Y] (μ ν : Measure Y) (q : ℝ) (ρ : ℝ → ℝ)
    (I : ℝ) : Prop :=
  0 < I ∧
  (∀ (n : ℝ → ℕ) (τ : ℝ), 0 < τ → Exposure ρ n τ →
    (∀ H : ℝ, 0 < H → ∀ δ > 0, ∀ᶠ a in 𝓝[>] (0:ℝ),
      withinLeCam (observationLaw μ ν q a (n a))
        (fun h => gaussianReal (h*Real.sqrt (τ*I)) 1) (Icc 0 H) δ) ∧
    (∀ b c : ℝ, 0 < b → b ≤ c →
      Tendsto (fun a => testingError μ ν q a (n a) b c) (𝓝[>] (0:ℝ))
        (𝓝 (2*(gaussianReal 0 1).real (Ici (b*Real.sqrt (τ*I)/2)))))) ∧
  SharpBoundary μ ν q ρ

/-- Finite second moment: E A² < 1. -/
def RegularStatement : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (r : Y → ℝ) (q : ℝ),
  IsLikelihoodRatio μ ν r → ν ≠ μ → 0 < q → q < 1 →
  Integrable (fun y => (q*r y)^2) μ → (∫ y, (q*r y)^2 ∂μ) < 1 →
  GaussianLimit μ ν q (fun a => a^2) (regularInformation μ r q)

/-- Critical case: moment root 2. -/
def CriticalStatement : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (r : Y → ℝ) (q : ℝ),
  IsLikelihoodRatio μ ν r → 0 < q → q < 1 → MomentRoot μ r q 2 →
  GaussianLimit μ ν q (fun a => a^2*Real.log a⁻¹) (criticalInformation μ r q)

/-- The measure C x^(-1-k) dx on (0,∞). -/
noncomputable def powerIntensity (k C : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity (fun x => ENNReal.ofReal (C*x^(-1-k)))

/-- N is the law of a Poisson random measure of intensity Λ on (0,∞).
Both the intensity and almost every realization have no mass on (-∞,0] and finite mass on every
(s,∞), s > 0. Its Laplace functional is the Poisson one for every bounded nonnegative
measurable test function which is zero on (-∞,s] for some s > 0. The boundedness and upper-tail
finiteness make the inner integral finite almost surely, and the intensity integral finite. -/
def IsPoissonLaw (N : Measure (Measure ℝ)) (Λ : Measure ℝ) : Prop :=
  IsProbabilityMeasure N ∧
  (∀ᵐ m ∂N, m (Iic 0) = 0 ∧ ∀ s > 0, m (Ioi s) < ∞) ∧
  Λ (Iic 0) = 0 ∧
  (∀ s > 0, Λ (Ioi s) < ∞) ∧
  ∀ (f : ℝ → ℝ), Measurable f → (∀ x, 0 ≤ f x) →
    (∃ M : ℝ, ∀ x, f x ≤ M) → ∀ s > 0, (∀ x ≤ s, f x = 0) →
    (∫ m, Real.exp (-(∫⁻ x, ENNReal.ofReal (f x) ∂m).toReal) ∂N) =
      Real.exp (∫ x, (Real.exp (-f x)-1) ∂Λ)

/-- With the indicated intensity support and tail finiteness, these conditions determine the
Poisson law completely. -/
def PoissonLawUnique : Prop :=
  ∀ (Λ : Measure ℝ) (N N' : Measure (Measure ℝ)), Λ (Iic 0) = 0 →
    (∀ s > 0, Λ (Ioi s) < ∞) → IsPoissonLaw N Λ → IsPoissonLaw N' Λ → N = N'

/-- Heavy case: moment root 1 < k < 2. The limit observes a Poisson random measure of intensity
(1+hx)ν(dx) with ν(dx) = τ c^k (Δ²/E[A^k log A]) x^(-1-k) dx, and the limiting error is that of
the simple test of h = 0 against h = b in the limit experiment. -/
def HeavyStatement : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (r : Y → ℝ) (q k : ℝ),
  IsLikelihoodRatio μ ν r → 0 < q → q < 1 → 1 < k → k < 2 → MomentRoot μ r q k →
  (∀ (n : ℝ → ℕ) (τ H : ℝ), 0 < τ → 0 < H → Exposure (fun a => a^k) n τ →
    ∃ Q : ℝ → Measure (Measure ℝ),
      (∀ h ∈ Icc 0 H, IsPoissonLaw (Q h)
        ((powerIntensity k (τ*(((1-q)/q)^k*(increment μ r q k)^2/tiltedMean μ r q k))).withDensity
          (fun x => ENNReal.ofReal (1+h*x)))) ∧
      (∀ δ > 0, ∀ᶠ a in 𝓝[>] (0:ℝ),
        withinLeCam (observationLaw μ ν q a (n a)) Q (Icc 0 H) δ) ∧
      (∀ b c : ℝ, 0 < b → b ≤ c → c ≤ H →
        Tendsto (fun a => testingError μ ν q a (n a) b c) (𝓝[>] (0:ℝ))
          (𝓝 (minimaxError (Q 0) (fun _ : Unit => Q b))))) ∧
  SharpBoundary μ ν q (fun a => a^k)

end RareExcursionDetectorSpec

namespace RareExcursionDetectorPublished
universe u

/-- Theorem 3 and Corollary 4, regular regime. -/
theorem detection_regular : RareExcursionDetectorSpec.RegularStatement.{u} := by sorry

/-- Theorem 3 and Corollary 4, critical regime. -/
theorem detection_critical : RareExcursionDetectorSpec.CriticalStatement.{u} := by sorry

/-- Theorem 3 and Corollary 4, heavy regime. -/
theorem detection_heavy : RareExcursionDetectorSpec.HeavyStatement.{u} := by sorry

/-- `IsPoissonLaw` determines the law of the limit. -/
theorem poisson_law_unique : RareExcursionDetectorSpec.PoissonLawUnique := by sorry

end RareExcursionDetectorPublished

end DetectorSection

section EntropySection

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

/-! ### Relative entropy of finite records -/
namespace RareRawRN
universe u
variable {Y : Type u} [MeasurableSpace Y]
/-- The length-indexed observable record. -/
def Word (Y : Type u) : Nat → Type u
  | 0 => PUnit.{u+1}
  | n+1 => Y × Word Y n
instance wordMS : (n : Nat) → MeasurableSpace (Word Y n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit.{u+1})
  | n+1 => @Prod.instMeasurableSpace Y (Word Y n) inferInstance (wordMS n)
/-- The iid null law on the observed record. -/

noncomputable def nullWord (μ : Measure Y) : (n : Nat) → Measure (Word Y n)
  | 0 => Measure.dirac PUnit.unit
  | n+1 => μ.prod (nullWord μ n)
/-- Conditional observed law given the previous hidden state; the new state is summed out. -/
noncomputable def rawWord (p : Bool → Bool → ℝ≥0∞) (μ ν : Measure Y) :
    (n : Nat) → Bool → Measure (Word Y n)
  | 0, _ => Measure.dirac PUnit.unit
  | n+1, s => p s false • μ.prod (rawWord p μ ν n false) +
                   p s true • ν.prod (rawWord p μ ν n true)
/-- The observed law after mixing over the initial hidden state. -/
noncomputable def observedWord (p : Bool → Bool → ℝ≥0∞) (μ ν : Measure Y)
    (w : Bool → ℝ≥0∞) (n : Nat) : Measure (Word Y n) :=
  w false • rawWord p μ ν n false + w true • rawWord p μ ν n true
/-- Background entry probability a and rare-state persistence q. -/
noncomputable def transition (a q : ℝ) : Bool → Bool → ℝ≥0∞
  | false, false => ENNReal.ofReal (1-a)
  | false, true => ENNReal.ofReal a
  | true, false => ENNReal.ofReal (1-q)
  | true, true => ENNReal.ofReal q
/-- Stationary distribution of the two-state chain. -/
noncomputable def stationary (a q : ℝ) : Bool → ℝ≥0∞
  | false => ENNReal.ofReal ((1-q)/(1-q+a))
  | true => ENNReal.ofReal (a/(1-q+a))
end RareRawRN

namespace RareExcursionKLSpec
open RareRawRN
variable {Y : Type*} [MeasurableSpace Y]

/-- Literal reverse relative entropy: iid background law first, observed stationary burst law second. -/
noncomputable def reverseKL (μ ν : Measure Y) (q a : ℝ) (n : ℕ) : ℝ≥0∞ :=
  InformationTheory.klDiv (nullWord μ n) (observedWord (transition a q) μ ν (stationary a q) n)

/-- The null multiplier q times the one-letter Radon–Nikodym derivative. -/
noncomputable def multiplier (μ ν : Measure Y) (q : ℝ) (y : Y) : ℝ :=
  q * (ν.rnDeriv μ y).toReal

/-- The positive-length prefix-product perpetuity on an iid background tape. The empty product
is included and subtracted, matching the original-law totalization. -/
noncomputable def perpetuity (μ ν : Measure Y) (q : ℝ) (w : ℕ → Y) : ℝ :=
  (∑' j, ∏ i ∈ Finset.range j, multiplier μ ν q (w i)) - 1

/-- The perpetuity increment is integrated as one finite difference, not two moments. -/
noncomputable def delta (μ ν : Measure Y) (q k : ℝ) : ℝ :=
  ∫ w, (1+perpetuity μ ν q w)^k-(perpetuity μ ν q w)^k
    ∂Measure.infinitePi (fun _ : ℕ => μ)

/-- Tilted log mean in the original multiplier law; Lean's log zero is zero. -/
noncomputable def tiltMean (μ ν : Measure Y) (q k : ℝ) : ℝ :=
  ∫ y, (multiplier μ ν q y)^k * Real.log (multiplier μ ν q y) ∂μ

/-- Unit positive moment root, nonarithmetic conditional positive log support,
and integrable tilted log. -/
def RootAssumptions (μ ν : Measure Y) (q k : ℝ) : Prop :=
  Integrable (fun y => (multiplier μ ν q y)^k) μ ∧
  (∫ y, (multiplier μ ν q y)^k ∂μ) = 1 ∧
  (∀ c : ℝ, 0 < c → ¬ (∀ᵐ y ∂μ, 0 < multiplier μ ν q y →
      Real.log (multiplier μ ν q y) ∈ AddSubgroup.zmultiples c)) ∧
  Integrable (fun y => (multiplier μ ν q y)^k * Real.log (multiplier μ ν q y)) μ

/-- Rate on original words and a finite-record error uniform in record length.
The explicit finiteness conjunct makes the conversion of Mathlib KL to real faithful. -/
def RateLaw (μ ν : Measure Y) (q : ℝ) (scale : ℝ → ℝ) (constant : ℝ) : Prop :=
  ∃ d : ℝ → ℝ, (∀ a ≥ 0, a ≤ q → a+q < 1 →
    (∀ n : ℕ, reverseKL μ ν q a n ≠ ∞) ∧
    Tendsto (fun n : ℕ => (reverseKL μ ν q a n).toReal/(n:ℝ)) atTop (𝓝 (d a)) ∧
    (2*a ≤ 1-q → ∀ n : ℕ, |(reverseKL μ ν q a n).toReal-(n:ℝ)*d a| ≤ 19*a/(1-q))) ∧
    Tendsto (fun a => d a/scale a) (𝓝[>] (0:ℝ)) (𝓝 constant)

/-- Finite-variance case: exact coefficient of the quadratic reverse entropy rate. -/
def RegularStatement : Prop :=
  ∀ (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (_hAC : ν ≪ μ)
    (q : ℝ) (_hq : 0 < q) (_hq1 : q < 1)
    (_hI : Integrable (fun y => (multiplier μ ν q y)^2) μ)
    (_hM : (∫ y, (multiplier μ ν q y)^2 ∂μ) < 1),
  let m₂ := ∫ y, (multiplier μ ν q y)^2 ∂μ
  RateLaw μ ν q (fun a => a^2) ((1+q)*(m₂-q^2)/(2*q^2*(1-q)*(1-m₂)))

/-- At unit second moment the normalized scale is a² log(1/a); the coefficient is positive. -/
def CriticalStatement : Prop :=
  ∀ (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (_hAC : ν ≪ μ)
    (q : ℝ) (_hq : 0 < q) (_hq1 : q < 1) (_hroot : RootAssumptions μ ν q 2),
  RateLaw μ ν q (fun a => a^2*Real.log a⁻¹)
    (((1-q)/q)^2*(delta μ ν q 2)^2/(2*tiltMean μ ν q 2))

/-- At a moment root strictly between 1 and 2, a^k is the normalized scale. The sign is flipped
from the Lyapunov singular coefficient because this is reverse relative entropy. -/
def HeavyStatement : Prop :=
  ∀ (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (_hAC : ν ≪ μ)
    (q : ℝ) (_hq : 0 < q) (_hq1 : q < 1) (k : ℝ) (_hk1 : 1 < k) (_hk2 : k < 2)
    (_hroot : RootAssumptions μ ν q k),
  RateLaw μ ν q (fun a => a^k)
    (-(Real.pi/Real.sin (Real.pi*k))*((1-q)/q)^k*(delta μ ν q k)^2/(k*tiltMean μ ν q k))
end RareExcursionKLSpec

namespace RareExcursionKLPublished
variable {Y : Type*} [MeasurableSpace Y]

/-- Theorem 5, regular regime. -/
theorem reverse_entropy_regular : RareExcursionKLSpec.RegularStatement (Y := Y) := by sorry

/-- Theorem 5, critical regime. -/
theorem reverse_entropy_critical : RareExcursionKLSpec.CriticalStatement (Y := Y) := by sorry

/-- Theorem 5, heavy regime. -/
theorem reverse_entropy_heavy : RareExcursionKLSpec.HeavyStatement (Y := Y) := by sorry

end RareExcursionKLPublished

end EntropySection
