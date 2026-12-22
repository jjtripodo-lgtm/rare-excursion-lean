"""REPRODUCIBLE_COMPUTATION / NOVELTY_UNVERIFIED. Finite exact controls."""
from fractions import Fraction as Q
from itertools import product


def check():
    points = [Q(1, 5), Q(1, 2), Q(1), Q(3), Q(5)]
    n = 0
    for t in [Q(1, 10), Q(2, 3), Q(8, 9)]:
        def gain(y):
            return (t+y)/(1+y)

        def kernel(y, x, b, c, scale=1):
            s = gain(y)*scale
            return (x/s)**(b-1) / (1+x/s)**(b+c) / s

        def weight(y, b, c):
            return y**(b-1) / ((t+y)**c * (1+y)**b)

        for x, y, b, c in product(points, points, range(1, 4), range(1, 4)):
            if weight(y, b, c)*kernel(y, x, b, c) != weight(x, b, c)*kernel(x, y, b, c):
                raise ArithmeticError('balance')
            n += 1
        # A nonunit scale should fail Kolmogorov's cycle identity.
        def cycle(x, y, z):
            return kernel(x,y,2,3,2)*kernel(y,z,2,3,2)*kernel(z,x,2,3,2)
        if cycle(*points[:3]) == cycle(*points[2::-1]):
            raise ArithmeticError('negative control')
    print(f'REPRODUCIBLE_COMPUTATION: {n} balance identities, 3 negative controls')


if __name__ == '__main__':
    check()
