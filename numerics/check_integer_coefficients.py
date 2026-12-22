"""Explicit integer-root coefficients of the matrix theorem on the exactly solvable family,
and the data of Figure 1. The exact hypergeometric form of lambda(t) is used."""
import mpmath as mp
mp.mp.dps = 60

def lam(b, k, t):
    # Exact: lambda(t) = -d/dc log E(1+tX)^(-c) at c=b, where
    # E(1+tX)^(-c) = B(b,k+c)/B(b,k) * 2F1(c,b;b+k+c;1-t).
    f = lambda c: mp.log(mp.beta(b, k+c))+mp.log(mp.hyp2f1(c, b, b+k+c, 1-t))
    return -mp.diff(f, b, h=mp.mpf(10)**(-15))

def m(b, k, s):
    return mp.gamma(b+s)*mp.gamma(b+k-s)/(mp.gamma(b)*mp.gamma(b+k))

def J(b, k):
    mu = mp.digamma(b+k)-mp.digamma(b)
    return (mu/mp.beta(b, k))**2/(k*mu), mu

print("NUMERICAL_EVIDENCE")
b = mp.mpf(2)/3
for k in (mp.mpf(1), mp.mpf(2)):
    j, mu = J(b, k)
    if k == 1:
        assert abs(j-1/mu) < mp.mpf(10)**(-30)
    else:
        m1 = m(b, k, 1); assert abs(j-((1+m1)/(1-m1))**2/(2*mu)) < mp.mpf(10)**(-30)
print("J(kappa=1) = 1/E[A log A] and J(kappa=2) = ((1+m1)/(1-m1))^2/(2E[A^2 log A]): OK")
# The hypergeometric form agrees with direct quadrature of E h(tX)/E g(tX).
t = mp.mpf("0.3"); k = mp.mpf(5)/2
X = lambda x: x**(b-1)*(1+x)**(-b-k)
num = mp.quad(lambda x: X(x)*(1+t*x)**(-b)*mp.log(1+t*x), [0, 1, 10, mp.inf])
den = mp.quad(lambda x: X(x)*(1+t*x)**(-b), [0, 1, 10, mp.inf])
assert abs(num/den-lam(b, k, t)) < mp.mpf(10)**(-15)
print("hypergeometric form of lambda(t): OK")
print("Figure 1: ratio of (lambda-P_m) to the predicted singular term")
for k, b in ((mp.mpf(1)/2, mp.mpf(2)/3), (mp.mpf(3)/2, mp.mpf(5)/4), (mp.mpf(5)/2, mp.mpf(2)/3)):
    j, _ = J(b, k); pred = mp.pi*j/mp.sin(mp.pi*k)
    m1, m2 = m(b, k, 1), m(b, k, 2)
    l1 = m1/(1-m1) if k > 1 else 0
    l2 = (m2*(1+m1)**2+2*m1**2*(1-m2))/(2*(1-m1)**2*(1-m2)) if k > 2 else 0
    row = []
    for e in range(-28, 0, 2):
        t = mp.mpf(10)**(mp.mpf(e)/4)
        row.append(f"({mp.nstr(t,4)},{mp.nstr((lam(b,k,t)-l1*t+l2*t*t)/t**k/pred,6)})")
    print(f"b={mp.nstr(b,4)} kappa={mp.nstr(k,3)}: "+" ".join(row))
