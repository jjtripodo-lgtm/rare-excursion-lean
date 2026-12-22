"""REPRODUCIBLE_COMPUTATION / NUMERICAL_EVIDENCE / NOVELTY_UNVERIFIED."""
from fractions import Fraction as F
from itertools import product
from math import prod

q = F(1,2)
c = (1-q*q)**2/(2*q**4)

def weight(n):
    return (n-2)*c if n >= 4 and n%2 == 0 else 0

def require(b):
    if not b:
        raise ArithmeticError("overlap failure")

for p, high in [(F(1,4),2), (F(1,2),1)]:
    m2 = p*high**2
    # All pairs among 4 starts, lengths 1..6. 9 frames total.
    intervals = [(i,i+l) for i in range(4) for l in range(1,7)]
    total = mean = F(0)
    for word in product([0,high],repeat=9):
        mass = prod(p if z else 1-p for z in word)
        x = sum(weight(v-u)*prod(word[u:v]) for u,v in intervals)
        mean += mass*x
        total += mass*x*x
    formula = F(0)
    for (u,v),(s,t) in product(intervals, repeat=2):
        overlap = max(0,min(v,t)-max(u,s))
        a,b = v-u,t-s
        formula += weight(a)*weight(b)*q**(a+b-2*overlap)*(m2**overlap-q**(2*overlap))
    require(total-mean**2 == formula and formula > 0)
    print("E A^2",m2,"exact variance",formula)

# Sum over all start displacements for fixed lengths at criticality.
# The overlapping shifts have a plateau in the intersection, then two slopes.
target = c*c/6*(((1+q*q)/(1-q*q))**2+(2*q/(1-q*q))**2)
require(target == F(123,8))
require(target != (c/2)**2 * ((1+q)/(1-q))**2 / 3)
for L in (50, 200, 800, 3200):
    total = 0.
    u = .5
    for a in range(4,L+1,2):
        for b in range(a,min(L,a+80)+1,2):
            w = 1 if b==a else 2
            x = u**(b-a)*(b-a+1+2*u*u*(1-u**(2*a-2))/(1-u*u))-(a+b-1)*u**(a+b)
            total += w*(a-2)*(b-2)*float(c)**2*x
    print("L",L,"scaled covariance",round(total/L**3,7),"target",float(target))
require(abs(total/L**3-float(target))<0.05)
