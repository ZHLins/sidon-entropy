"""Integer replay of the two weighted partitions. No Decimal logarithms or exponentials.

Floating point merely proposes weights. Each acceptance test uses integer
arithmetic. Vertex numerators share a denominator and orders are rational.
The same straight-line inequalities can be checked with stored weights.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import exp, factorial, isqrt, log, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
BITS = 64
R = 1 << BITS
S = 1 << 112
PAIRS = list(combinations(range(5), 2))
ROOT = tuple(tuple(60 + (1620 // (i+1) if j <= i else 0)
                   for j in range(5)) for i in range(5))

def require(p, msg):
    if not p:
        raise ValueError(msg)

def lower_log(x, y):
    """Return an integer lower bound for R log2(x/y) with x,y positive."""
    require(x > 0 and y > 0, "log domain")
    k = x.bit_length() - y.bit_length()
    # Normalize x/y to the interval [1,2).
    if k >= 0:
        y <<= k
    else:
        x <<= -k
    if x < y:
        x <<= 1
        k -= 1
    v = S*x // y
    for _ in range(BITS):
        v = v*v // S
        k *= 2
        if v >= 2*S:
            v //= 2
            k += 1
    return k

@lru_cache(maxsize=200000)
def low(n):
    return lower_log(n, 1)

@lru_cache(maxsize=200000)
def high(n):
    return -lower_log(1, n)

def upper_power(d, n, den):
    """Return a bound from above for S times (1/d)^(n/den)."""
    k = n*R // den
    # Read k/R from the least significant fractional bit.
    v = S
    for _ in range(BITS):
        v = isqrt(v*S // (d**(k%2))) + 1
        k >>= 1
    return v // d**k + 1

@lru_cache(maxsize=50000)
def uniform(n, den):
    # Upper bound on R log2(Q(u)/m^a).
    value = 5*S + sum(c*upper_power(d, n, den) for c,d in ((30,2),(10,4),(20,6),(5,24)))
    return -lower_log(S, value)

COUNTS = []
for word in combinations_with_replacement(range(5), 4):
    z = tuple(word.count(i) for i in range(5))
    f = prod(factorial(i) for i in z)
    COUNTS.append((z, lower_log(625, f), log(625/f)))
require(len(COUNTS) == 70, "count set")

def price(vertices, den, l, h, unit, weights):
    require(len(weights) == 70 and all(type(w) is int and w >= 0 for w in weights), "weights")
    total = sum(weights)
    require(total > 0, "empty witness")
    entropy = total*low(total)
    intercept = 0
    moments = [0]*5
    for weight,(z,c,_) in zip(weights,COUNTS):
        if weight:
            entropy -= weight*high(weight)
            intercept += weight*c
            for i in range(5):
                moments[i] += weight*z[i]
    require(sum(moments) == 4*total, "moments")
    # The minimum over vertices is valid for both positive order endpoints.
    slope = intercept - 4*total*high(den) + min(
        sum(moments[i]*low(v[i]) for i in range(5)) for v in vertices)
    gap = min(entropy*unit + n*slope - total*unit*uniform(n,unit) for n in (l,h))
    return gap, total*unit

def propose(vertices, den, l, h, unit):
    # Proposal only. Its precision cannot justify an acceptance.
    a = (l+h)/(2*unit)
    v = [log(sum(row[i] for row in vertices)/(5*den)) for i in range(5)]
    logs = [a*(c+sum(k*x for k,x in zip(z,v))) for z,_,c in COUNTS]
    m = max(logs)
    rows = [exp(x-m) for x in logs]
    norm = sum(rows)
    for scale in (10**10, 10**15):
        weights = [round(x/norm*scale) for x in rows]
        gap, size = price(vertices, den, l, h, unit, weights)
        if gap > 0:
            return gap, size, weights
    raise ValueError("weighted leaf failed")

def replay(mode, l, h, accept=None):
    stream = iter((HERE/("partition_"+mode+".txt")).read_text(encoding="ascii").strip())
    count = Counter()
    def visit(vertices,den,l,h,unit):
        op = next(stream, None)
        require(op is not None, "short stream")
        count[op] += 1
        if op == "W":
            gap,size,weights = propose(vertices,den,l,h,unit)
            require(gap > 0, "nonpositive gap")
            if accept is not None:
                accept(count["W"],gap,size,vertices,den,l,h,unit,weights)
            return gap//size
        if op in "LB":
            require(op == "L" or mode == "window", "unexpected biased leaf")
            ref = (1,)*5 if op == "L" else (1384,779,779,779,779)
            require(all(100*v[i]*ref[j] <= 101*v[j]*ref[i]
                        for v in vertices for i in range(5) for j in range(5)), "neighborhood")
            return R
        if op == "A":
            return min(visit(vertices,den,2*l,l+h,2*unit),
                       visit(vertices,den,l+h,2*h,2*unit))
        require(op in "0123456789", "edge code")
        i,j = PAIRS[int(op)]
        mid = tuple(x+y for x,y in zip(vertices[i],vertices[j]))
        twice = tuple(tuple(2*x for x in row) for row in vertices)
        def child(k):
            return twice[:k]+(mid,)+twice[k+1:]
        return min(visit(child(i),2*den,l,h,unit),visit(child(j),2*den,l,h,unit))
    bound = visit(ROOT,1920,l,h,10**8)
    require(next(stream,None) is None, "trailing data")
    expected = (76319,36112,2048,0) if mode == "lower" else (2509,1228,4,23)
    require((sum(count.values()),count["W"],count["L"],count["B"]) == expected, "tallies")
    require(bound > 0, "insufficient precision")
    print(mode, "PASS", count["W"], "weighted leaves,", 10*count["W"],
          "vertex-endpoint comparisons, scaled log2 margin at least",bound,flush=True)

if __name__ == "__main__":
    replay("window",1362064664,1362064665)
    replay("lower",445000000,1362064664)
    print("PASS: integer acceptance for all 37,340 weighted leaves. Margin unit = 2^-64 bits.")
