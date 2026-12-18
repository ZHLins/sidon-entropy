"""Integer bounds for the global crossing, conditional on the two local regions
and the Hessian bound proved in the paper and verified by verify_global.py.
No floating-point comparisons. Enumerate the ordered words independently.
"""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product
from math import prod
from check_witness import X, Y, N, S, enclosing, counts, score

def require(ok, name):
    if not ok:
        raise ArithmeticError(name)

def check():
    D = 2**96
    a, b = F(N, D), F(N+1, D)
    require(F('13.62064664') < a < b < F('13.62064665'), 'window')
    ratio = F(X, Y) / F(1384, 779)
    require(F(100,101) < ratio < F(101,100), 'biased neighborhood')
    weights = (X, Y, Y, Y, Y)
    bins = defaultdict(int)
    for word in product(range(5), repeat=4):
        bins[tuple(sorted(word))] += prod(weights[i] for i in word)
    require(len(bins) == 70 and sum(bins.values()) == sum(weights)**4, 'total')
    # T = sum (M/m)^a, J = sum z_1 (M/m)^a.
    T = [0, 0]
    J = [0, 0]
    T_right, J_right = 0, 0
    for word, w in bins.items():
        base = F(625*w, 24*sum(weights)**4)
        require(0 < base <= F(499,500), 'monotone bases and peak')
        low_right = enclosing(base, N+1)[0]
        T_right += low_right
        J_right += word.count(0)*low_right
        for k, val in enumerate(enclosing(base, N)):
            T[k] += val
            J[k] += word.count(0)*val
    U = score(counts((1,)*5), N)
    require(tuple(T) == score(counts(weights), N), 'histogram')
    gap = F(T[0]-U[1], T[1])
    require(gap > F(1,10**31), 'log gap')
    mean = F(4*X, X+4*Y)
    # All normalized terms decrease. Use opposite endpoints to enclose
    # the entire closed interval, including both crossings.
    lo, hi = F(J_right,T[1])-mean, F(J[1],T_right)-mean
    require(F(1,10**19) < lo <= hi < F(2,10**19), 'uniform moment bounds')
    g2 = F(5,4)*b*b*hi*hi
    require(g2 < F(1,10**35), 'squared log-gradient norm')
    require(F(5,64)*g2 < F(1,10**36), 'heavy probability displacement')
    require(F('0.3075556169797450') < mean/4-F(1,10**18) < mean/4 < F('0.3075556169797452'), 'decimal')
    require(gap > g2/2, 'positive certified minimum in K(r)')
    require(score(counts(weights), N+1)[1] < score(counts((1,)*5), N+1)[0],
            'strict improvement on the right')
    require(b-a == F(1,D), 'width')
    print('PASS: left log gap > 10^-31 and squared gradient norm < 10^-35.')
    print('PASS: 10^-19 < tilted heavy-count residual < 2*10^-19 throughout the dyadic bracket.')
    print('PASS: right witness beats uniform; width = 2^-96.')
    print('Combine with the Hessian and global exclusions in the paper.')
if __name__ == '__main__':
    check()
