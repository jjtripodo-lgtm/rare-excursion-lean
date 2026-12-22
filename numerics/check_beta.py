"""Reversible beta-prime benchmark for the transfer-matrix singularity.

REPRODUCIBLE_COMPUTATION / NUMERICAL_EVIDENCE / NOVELTY_UNVERIFIED.
Python 3 and mpmath. The cancellations use high precision, not interval proof.
The stationary integral is evaluated at argument 1-t, without supplying the
connection formula or the target coefficient to the Lyapunov evaluator.
"""

from fractions import Fraction as Q
from math import ceil, comb, prod
import mpmath as mp


def analytic_terms(b, k):
    """Exact rational triangular solve of the polynomial corrector."""
    d = ceil(k) - 1
    moments = [prod((b + i) / (b + k - 1 - i) for i in range(j))
               for j in range(d + 1)]
    # h[j][s] = [t^s y^j]H_t(y).
    h = [[Q(0)] * d for _ in range(d + 1)]
    for s in range(d):
        for ell in range(1, d + 1):
            val = Q((-1)**(ell + 1), ell) if s == 0 else Q(0)
            for j in range(1, d + 1):
                for r in range(max(0, j - ell), min(s, j) + 1):
                    if r == 0 and j == ell:
                        continue
                    # [t^r y^ell]((t+y)/(1+y))^j.
                    coeff = comb(j, r) * (-1)**(ell-j+r) * comb(ell+r-1, j-1)
                    val += h[j][s-r] * moments[j] * coeff
            h[ell][s] = val / (1 - moments[ell])
    return [sum(h[j][i-j] * moments[j] for j in range(1, i + 1))
            for i in range(1, d + 1)]


def real(q):
    return mp.mpf(q.numerator) / q.denominator


def lyapunov(b, k, t):
    # -d/dz log E[(1+tX)^(-b-z)] at z=0 for X ~ BetaPrime(b,k).
    def integral(z):
        return mp.beta(b, k+b+z) * mp.hyp2f1(b, b+z, 2*b+k+z, 1-t)
    return -mp.diff(integral, 0) / integral(0)


def row(bq, kq):
    b, k = real(bq), real(kq)
    poly = [real(x) for x in analytic_terms(bq, kq)]
    mu = mp.digamma(b+k) - mp.digamma(b)
    delta = mu / mp.beta(b, k)
    canonical = delta**2 / (k * mu)
    is_integer = kq.denominator == 1
    target = canonical * ((-1)**(int(k)+1) if is_integer else mp.pi/mp.sinpi(k))

    def residual(t):
        regular = mp.polyval(poly[::-1] + [0], t)
        return (lyapunov(b, k, t) - regular) / t**k

    s, t = mp.mpf('1e-12'), mp.mpf('1e-20')
    u, v = residual(s), residual(t)
    # The log slope removes the additional t^k constant at integer k.
    if is_integer:
        raw = u / mp.log(1/s)
        estimate = (v-u) / mp.log(s/t)
    else:
        raw, estimate = u, v
    rel = abs(estimate / target - 1)
    print(f'{str(bq):>4} {str(kq):>4} {mp.nstr(target, 12):>17}'
          f' {mp.nstr(raw, 9):>15} {mp.nstr(estimate, 12):>17}'
          f' {mp.nstr(rel, 4):>11}', flush=True)
    if rel >= mp.mpf('1e-6'):
        raise ArithmeticError((bq, kq, rel))


if __name__ == '__main__':
    mp.mp.dps = 145
    print('NUMERICAL_EVIDENCE / NOVELTY_UNVERIFIED')
    print('   b    k            target      raw(1e-12)          estimate   rel.error')
    for j in range(1, 11):
        row(Q(2, 3) if j % 3 else Q(5, 4), Q(j, 2))
