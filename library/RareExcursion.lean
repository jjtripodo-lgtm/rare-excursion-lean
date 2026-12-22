module

public import ExcursionAllRoots
public import ExcursionExplicitConstants
public import ExcursionGoldieOriginalLaw
public import ExcursionHavretFiniteTilt
public import ExcursionHavretLiteralCounterexample
public import ExcursionRenewalExample
public import ExcursionRenewalLaw
public import ExcursionBetaPrimeBalance
public import ExcursionBetaPrimeTilt
public import RareBoundedExposureCanonical
public import RareExcursionLiteralKL
public import RareGaussianEmissionExample
public import RareGaussianStandardization
public import RareLimitRateConsistency
public import RareObservedPoissonBracketRisk
public import RareObservedPoissonEntropy
public import RareOriginalHeavyExtreme
public import RareRawAnyHGaussianEndpoints
public import RareRawGaussianAllExposure
public import RareRawGaussianMinimax
public import RareRawHeavyPoissonExperiment
public import RareSingletonComparison

/-!
# Rare hidden excursions: the proof library

This file collects the endpoints of the library. The numbers are those of the paper.

* Theorem 1: `ExcursionAllRoots.actual_all_positive_roots`
* Theorem 3: `RarePhysicalFamilyApprox.original_regular_gaussian_anyH`,
  `RarePhysicalFamilyApprox.original_critical_gaussian_anyH`,
  `RarePhysicalFamilyApprox.original_heavy_poisson_experiment`
* Corollary 4: `RarePhysicalFamilyApprox.original_regular_gaussian_minimax`,
  `RarePhysicalFamilyApprox.original_critical_gaussian_minimax`,
  `RarePhysicalFamilyApprox.original_heavy_shell_bracket_risk_limit`; at vanishing and diverging
  exposure `RarePhysicalFamilyApprox.original_regular_gaussian_extreme_exposures`,
  `RarePhysicalFamilyApprox.original_critical_gaussian_extreme_exposures`,
  `RarePhysicalFamilyApprox.original_heavy_extreme_risk`
* Theorem 5: `RareExcursionLiteralKL.regular_emission_only`,
  `RareExcursionLiteralKL.critical_emission_only`, `RareExcursionLiteralKL.heavy_emission_only`
* Theorem 6 and Corollary 7(a): `ExcursionRenewalLaw.integer_root_law`
* Corollary 7(b): `ExcursionRenewalLaw.integer_root_coefficient`
* Corollary 7(c): `ExcursionRenewalExample.example_loglog`
* Lemma 8, the tail of the perpetuity:
  `ExcursionRenewalEquation.iid_power_tail_and_uniform_bound`
* Proposition 15, the comparison with independent blocks:
  `RarePhysicalFamilyApprox.original_regular_bounded_canonical_comparison`,
  `RarePhysicalFamilyApprox.original_root_bounded_canonical_comparison`

Further files check these statements of the paper. They are not among the compared statements.

* Corollary 2(a), and the explicit law of Corollary 2(b):
  `ExcursionHavretFiniteTilt`, `ExcursionHavretLiteralCounterexample`
* The formulas at roots one and two and the closed forms of the information constants:
  `ExcursionExplicitConstants`
* The heavy testing error as an integral of `min(1, L)`: `RareObservedPoissonBracketRisk`. Here `L` is
  a density of the tilted Poisson law. It is not identified with the formula in the paper.
* Example 1, Gaussian emissions: `RareGaussianEmissionExample`
* The relative entropy of the limit experiments: `RareObservedPoissonEntropy`,
  `RareLimitRateConsistency`
-/
