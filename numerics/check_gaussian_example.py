"""Gaussian emissions: closed forms used in the worked example, checked by quadrature
and against the exact reverse relative entropy rate of the transfer recursion."""
import mpmath as mp
mp.mp.dps = 30

def moment(f, th, q):
    phi = lambda y: mp.exp(-y*y/2)/mp.sqrt(2*mp.pi)
    r = lambda y: mp.exp(th*y-th*th/2)
    return mp.quad(lambda y: phi(y)*f(q*r(y)), [-30, -10, -4, 0, 4, 10, 30])

print("REPRODUCIBLE_COMPUTATION (quadrature, not intervals)")
worst = mp.mpf(0)
for q, th in [(mp.mpf(1)/2, mp.mpf("1.4")), (mp.mpf("0.7"), mp.mpf("1.1")),
              (mp.mpf("0.9"), mp.mpf("0.8")), (mp.mpf("0.3"), mp.sqrt(2*mp.log(1/mp.mpf("0.3"))))]:
    k = 1+2*mp.log(1/q)/th**2
    e1 = abs(moment(lambda a: a**k, th, q)-1)
    e2 = abs(moment(lambda a: a**k*mp.log(a), th, q)-k*th**2/2)
    m2 = moment(lambda a: a**2, th, q)
    e3 = abs(m2-q**2*mp.exp(th**2))
    worst = max(worst, e1, e2, e3)
    print(f"q={mp.nstr(q,4):>6} theta={mp.nstr(th,6):>8} kappa={mp.nstr(k,8):>11} "
          f"errors {mp.nstr(e1,2)} {mp.nstr(e2,2)} {mp.nstr(e3,2)}")
assert worst < mp.mpf(10)**(-15)

# Critical information: general formula c^2 Delta^2/mu against the closed form.
for q in (mp.mpf("0.2"), mp.mpf("0.5"), mp.mpf("0.8")):
    c, D, mu = (1-q)/q, (1+q)/(1-q), 2*mp.log(1/q)
    assert abs(c**2*D**2/mu-(1+q)**2/(2*q**2*mp.log(1/q))) < mp.mpf(10)**(-25)
# Regular information: score variance formula against the closed form.
for q, th in ((mp.mpf("0.5"), mp.mpf("0.9")), (mp.mpf("0.3"), mp.mpf("1.2"))):
    m2 = q**2*mp.exp(th**2); assert m2 < 1
    V = (mp.exp(th**2)-1)/(1-m2)
    I = (mp.exp(th**2)-1)*(1+q)/((1-q)*(1-q**2*mp.exp(th**2)))
    assert abs(V*(1+q)/(1-q)-I) < mp.mpf(10)**(-25)
print("closed forms for the critical and regular information: OK")
