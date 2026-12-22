"""REPRODUCIBLE_COMPUTATION / NOVELTY_UNVERIFIED. No simulation or fitted data."""
from fractions import Fraction as F
from itertools import product
from math import prod


def require(ok):
    if not ok:
        raise ArithmeticError("detector control failed")


def path_likelihood(x, a, q, allowed):
    # Enumerate paths independently of the forward transfer and excursion methods.
    out = 0
    for w in product([0, 1], repeat=len(x)):
        prev, mass = 0, 1
        for i, state in enumerate(w):
            p = q if prev else (a if i in allowed else 0)
            mass *= p*x[i] if state else 1-p
            prev = state
        out += mass
    return out


def transfer(x, a, q):
    t = a*(1-q)/(q*(1-a))
    y, u = 0, 1
    for r in x:
        u *= (1-a)*(1+y)
        y = q*r/(1-a)*(t+y)/(1+y)
    return u*(1+(1-a)*y/(1-q))


def visits(x, q):
    # Right censor by taking the conditional expectation of the omitted tail.
    z, ans = 1, []
    for r in x[::-1]:
        z = r*(1-q+q*z)
        ans.append(z)
    return ans[::-1]


def derivative(x, q, allowed):
    u, v = 0, 0
    for i, r in enumerate(x):
        b = int(i in allowed)
        u, v = u-b+(1-q)*v, (b+q*v)*r
    return u+v


def run():
    n, a = 6, F(1, 61)
    count = wrong = 0
    for q, p, lo in [(F(4,5), F(1,4), F(1,4)),
                     (F(1,2), F(1,4), F(0)),
                     (F(1,3), F(1,2), F(1,2))]:
        # m2 above, equal to, and below 1 respectively.
        hi = (1-(1-p)*lo)/p
        m2 = q*q*(p*hi**2+(1-p)*lo**2)
        score2 = diag = F(0)
        for allowed in [set(range(n)), {0, 1, 4}, {1, 2, 5}]:
            total = deriv = F(0)
            for w in product([0, 1], repeat=n):
                x = [hi if i else lo for i in w]
                mass = prod(p if i else 1-p for i in w)
                v = visits(x, q)
                score = sum(v[i]-1 for i in allowed)
                require(derivative(x, q, allowed) == score)
                exact = path_likelihood(x, a, q, allowed)
                total += mass*exact
                deriv += mass*score
                if len(allowed) == n:
                    require(transfer(x, a, q) == exact)
                    wrong += int(prod(1+a*(z-1) for z in v) != exact)
                    score2 += mass*score**2
                    diag += mass*sum((z-1)**2 for z in v)
                count += 1
            require(total == 1 and deriv == 0)
        # Censored visit variance recursion, with exact covariance q^lag.
        vv = F(0)
        predicted = F(0)
        for j in range(n-1, -1, -1):
            vv = m2*vv + m2/(q*q)-1
            predicted += vv*(1+2*sum(q**i for i in range(1,j+1)))
        require(score2 == predicted and score2 > diag)
        print("E A^2",m2,"score variance",score2,"diagonal-only",diag)
    require(wrong > 0)
    print(count,"word/schedule pairs,",wrong,"independent-product failures in 192 full-schedule comparisons")


if __name__ == "__main__":
    run()
