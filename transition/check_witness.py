"""Cross-check the two signs by enumerating ordered words. Python standard library.
This program supplies no inputs to Lean. The Lean integer comparison is independent.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt, prod
from decimal import Decimal, localcontext

# Use a different fixed-point precision from the Lean calculation.
S = 10**50
N = 1079138806225652590418439004118
X = 1776637226159714414
Y = 10**18


def counts(weights):
    """Collect 625 word probabilities by sorted word, using exact integer masses."""
    bins = defaultdict(int)
    for word in product(range(5), repeat=4):
        bins[tuple(sorted(word))] += prod(weights[i] for i in word)
    denom = sum(weights)**4
    if len(bins) != 70 or sum(bins.values()) != denom:
        raise ArithmeticError("Count enumeration failed")
    # Divide each mass by 24/625 for the comparison.
    return Counter(Fraction(n * 625, denom * 24) for n in bins.values())


def enclosing(base, n):
    """Bound base**(n/2**96), scaled by S**16. Read binary digits low to high."""
    if not 0 < n < 2**100 or not 0 < base <= 1:
        raise ArithmeticError("Out of range")
    lo = hi = S
    for bit in range(100):
        factor = base if (n >> bit) & 1 else Fraction(1)
        p, q = factor.numerator, factor.denominator
        lo = isqrt(lo*S*p // q)
        hi = isqrt(hi*S*p // q) + 1
    return lo**16, hi**16


def score(histogram, n):
    terms = [(count, enclosing(x, n)) for x, count in histogram.items()]
    return tuple(sum(mult * pair[j] for mult, pair in terms) for j in (0, 1))


def main():
    u = counts((1,)*5)
    v = counts((X, Y, Y, Y, Y))
    if max(v) > Fraction(499, 500):
        raise ArithmeticError("The peak bound failed")
    for k in (N, N+1):
        a, b = score(u, k), score(v, k)
        lo = b[0] - a[1]
        hi = b[1] - a[0]
        if not (hi < 0 if k > N else lo > 0):
            raise ArithmeticError("The expected strict comparison failed")
        # Sign checks are complete. The following decimals are for display only.
        with localcontext() as ctx:
            ctx.prec = 43
            print(f"a = {Decimal(k)/2**96}")
            print(f"  scaled power difference, approx. {Decimal(lo+hi)/(2*S**16):+.12E}")
    print("PASS: both signs verified by integer arithmetic on the 625 ordered words.")


if __name__ == "__main__":
    main()

