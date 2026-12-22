# Rare hidden excursions in Lean

John Tripodo · Lean 4.36.0 · Apache-2.0

A sensor records noise. Now and then a hidden system switches on for a while and changes the
readings. How many readings are needed to tell whether this ever happens? When rare large bursts
dominate, the answer depends on one constant. The same constant determines the coefficient at
the specified singular scale of the Lyapunov exponent of a product of random 2×2 matrices studied
by Derrida and Hilhorst.

This repository proves the main theorems of the paper *Havret's positive-root conjecture for random
matrix products and the detection of rare hidden excursions*.

## What is proved

`Challenge.lean` states the results from Mathlib alone. It is the file to read. All names below
begin with `RareExcursion`.

| Paper | Statement | Content |
|---|---|---|
| Theorem 1 | `MatrixPublished.matrix_coefficient` | The coefficient of the exponent remainder at scale t^k (noninteger k) or t^k log(1/t) (integer k), for every positive nonarithmetic moment root. It is nonzero exactly when the tilted log mean is finite; otherwise the remainder is little-o at that scale and its first nonzero order is not specified by Theorem 1. |
| Theorem 6, Corollary 7(a) | `RenewalPublished.renewal_law` | The integer-root renewal asymptotic for every nonconstant law covered by Theorem 6, including arithmetic laws and infinite tilted means. Its signed-divergence consequence for strictly positive multipliers adapts Havret's Theorem A(2). |
| Corollary 7(b), (c) | `RenewalPublished.renewal_size` | The remainder has the order of Theorem 1 exactly when the tilted log mean is finite. For one explicit infinite-mean law, its smaller leading order and constant. |
| | `RenewalPublished.example_law_exists` | That explicit law satisfies the hypotheses. |
| Theorem 3, Corollary 4 | `DetectorPublished.detection_regular`, `detection_critical`, `detection_heavy` | The Gaussian or Poisson limit of the observed experiment in Le Cam distance, and the limit of the least testing error. |
| | `DetectorPublished.poisson_law_unique` | For intensities supported on (0,∞) with finite mass on every (s,∞), s > 0, the bounded-test Laplace characterization determines the law. |
| Theorem 5 | `KLPublished.reverse_entropy_regular`, `reverse_entropy_critical`, `reverse_entropy_heavy` | The rate of the relative entropy of pure noise from the hidden Markov record. |

Three things are written differently from the paper.

- The Poisson limit is specified by probability, support and finite upper tails of its realizations,
  matching support and upper-tail finiteness of its intensity, and a Laplace identity for bounded
  nonnegative measurable tests vanishing on (-∞,s] for some s > 0. `poisson_law_unique` proves
  that the conditions determine its law.
- In the heavy regime the limiting testing error is the least error between two Poisson
  experiments. The paper rewrites it as an expectation of the likelihood ratio.
- In the detection statements the information constants use the perpetuity. The paper also gives
  closed forms.

The library also proves statements that are not among the compared ones: Corollary 2(a) on Havret's
conjecture, the vanishing singular coefficient of the explicit law in Corollary 2(b), the closed forms,
the formulas at roots one and two, the Gaussian example and the relative entropies of the limit
experiments.

## Check it

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The last command needs Linux with Bubblewrap. It confirms that `Solution.lean` proves exactly the
statements in `Challenge.lean` and uses only `propext`, `Classical.choice` and `Quot.sound`.
`Challenge.lean` leaves its proofs open on purpose.

## Layout

- `Challenge.lean`: definitions and statements
- `Solution.lean` and the four `RareExcursion…Solution.lean` files: the proofs, joined to the library
- `library/`: the proof library. `library/RareExcursion.lean` lists its endpoints.
  `library/RareExcursionStatements.lean` repeats the definitions of `Challenge.lean`. The library
  uses some of them directly, and the `…Solution.lean` files join the rest.
  Some comments use an earlier numbering: "Lemma 2" is Lemma 8 of the paper and "Lemma 4" is
  Proposition 15.
- `numerics/`: numerical checks of the formulas in the paper. No proof uses them.

AI systems were used extensively in the mathematics, the Lean proofs and the writing. John Tripodo
takes responsibility for the content.
