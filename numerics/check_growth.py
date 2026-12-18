"""Checks for the denominator rule and proportional limit. Python standard library only."""
from math import log, log1p, lgamma, floor, ceil, factorial
from fractions import Fraction
from functools import lru_cache

def c(j):
    return j*log1p(1/j) if j else 0.

def minimizer(r):
    k=1
    while r>k*c(k):
        if r<(k+1)*c(k):
            return r/c(k)
        k+=1
    return k

@lru_cache(None)
def b(j):
    return Fraction(j**j,factorial(j))

def score(h,n,s):
    u,v=divmod(s,n)
    return b(u)**(n-v)*b(u+1)**v/s**h

def interpolate(x):
    j=floor(x)
    return (j*log(j) if j else 0)-lgamma(j+1)+(x-j)*c(j)

def limit(r):
    x=minimizer(r)
    return (r*(1+log(x/r))-interpolate(x))/log(2.)

def rate(h,n,s):
    return (h*log(s)-lgamma(h+1)-n*interpolate(s/n))/(n*log(2.))

def main():
    count=0
    for n in range(2,44):
        for h in range(2,122):
            x=n*minimizer(h/n)
            if not h<x<h+n:
                raise ValueError((h,n,x))
            # The full search compares reduced rationals, with the common h! omitted.
            values=[(score(h,n,s),s) for s in range(h,h+n+1)]
            values.sort()
            if values[0][0]==values[1][0] or values[0][1] not in {floor(x),ceil(x)}:
                raise ValueError((h,n,x,values[:2]))
            count+=1
    print(f"PASS {count} finite pairs. All exact minima are unique and in the predicted two-point set.")
    print("For h=n-1: n, optimal denominator/n, optimal entropy/n, improvement/n (bits)")
    for n in (5,10,100,1000,10000,1000000):
        h=n-1
        a=n*minimizer(h/n)
        s=max({floor(a),ceil(a)},key=lambda s:rate(h,n,s))
        print(n,*(f"{v:.10f}" for v in (s/n,rate(h,n,s),rate(h,n,s)-rate(h,n,n))))
    gain=(log(2)-1-log(log(2)))/log(2)
    if abs(limit(1)-1/log(2)-gain)>1e-12:
        raise ValueError("gain")
    print(f"limit {1/log(2):.10f} {limit(1):.10f} {gain:.10f}")
    print("The grid and printed rates are diagnostics. The limit proof is analytic.")

if __name__=="__main__":
    main()
