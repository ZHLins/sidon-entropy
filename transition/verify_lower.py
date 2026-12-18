"""Directed interval certificate using Python's standard decimal library.

The Decimal contexts round arithmetic outward. Context.exp and Context.ln
are correctly rounded to nearest. One adjacent representable number in
each direction therefore encloses their exact values.
"""
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O and without PYTHONOPTIMIZE.")

DOWN = Context(prec=30, rounding=ROUND_FLOOR)
UP = Context(prec=30, rounding=ROUND_CEILING)
NEAREST = Context(prec=30, rounding=ROUND_HALF_EVEN)

class Interval:
    def __init__(self, lower, upper=None):
        self.lo = Decimal(lower)
        self.hi = self.lo if upper is None else Decimal(upper)
        assert self.lo <= self.hi

    def __add__(self, other):
        other = as_interval(other)
        return Interval(DOWN.add(self.lo, other.lo), UP.add(self.hi, other.hi))

    __radd__ = __add__

    def __sub__(self, other):
        other = as_interval(other)
        return Interval(DOWN.subtract(self.lo, other.hi),
                        UP.subtract(self.hi, other.lo))

    def __rsub__(self, other):
        return as_interval(other) - self

    def __neg__(self):
        return Interval(self.hi.copy_negate(), self.lo.copy_negate())

    def __mul__(self, other):
        other = as_interval(other)
        pairs = [(l, r) for l in (self.lo,self.hi) for r in (other.lo,other.hi)]
        return Interval(min(DOWN.multiply(l, r) for l, r in pairs),
                        max(UP.multiply(l, r) for l, r in pairs))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = as_interval(other)
        assert other.hi < 0 or other.lo > 0
        return self * Interval(DOWN.divide(Decimal(1), other.hi),
                              UP.divide(Decimal(1), other.lo))

    def exp(self):
        return Interval(NEAREST.next_minus(NEAREST.exp(self.lo)),
                        NEAREST.next_plus(NEAREST.exp(self.hi)))

    def ln(self):
        assert self.lo > 0
        return Interval(NEAREST.next_minus(NEAREST.ln(self.lo)),
                        NEAREST.next_plus(NEAREST.ln(self.hi)))

    def __pow__(self, exponent):
        exponent = as_interval(exponent)
        if exponent.lo == exponent.hi == 0:
            return Interval(1)
        if self.lo == 0:
            assert exponent.lo > 0
            if self.hi == 0:
                return Interval(0)
            return Interval(0, (Interval(self.hi)**exponent).hi)
        return (exponent*self.ln()).exp()

def as_interval(x):
    return x if isinstance(x,Interval) else Interval(x)

ZERO, ONE, TWO = Interval(0), Interval(1), Interval(2)

def enclosure(lo, hi, denominator):
    return Interval(lo, hi) / denominator

def derivative(k, a, t):
    plus, minus = ONE + t, ONE - t
    # In exact arithmetic plus and minus lie in [0, 2].
    # An outward rounding at the endpoint can include a tiny negative number.
    if minus.lo < 0:
        minus = Interval(0, minus.hi)
    sums = ZERO
    for j in range(k + 1):
        e, f = a*j, a*(k-j)
        weight = (Interval(comb(k,j)) / (TWO**k))**a
        if j:
            sums += weight*e*plus**(e-1)*minus**f
        if k-j:
            sums -= weight*f*plus**e*minus**(f-1)
    return sums

def hyperbolic_lower(k, a, t0, t1, unit):
    """Monotone enclosures after pairing the j and k-j terms."""
    hi = enclosure(t1,t1,unit)
    lo = enclosure(t0,t0,unit)
    wh = ((ONE+hi)/(ONE-hi)).ln()/TWO
    wl = ((ONE+lo)/(ONE-lo)).ln()/TWO
    v = enclosure(t0,t1,unit)
    bracket = ZERO
    if k%2 == 0:
        bracket -= k * Interval(comb(k,k//2))**a
    for j in range(k//2+1,k+1):
        b = 2*j-k
        eh = (b*Interval(a.hi)*wh).exp()
        cosh_hi = (eh + ONE/eh)/TWO
        if t0:
            el = (b*Interval(a.lo)*wl).exp()
            sinh_lo = (el - ONE/el)/(TWO*lo)
        else:
            sinh_lo = b*Interval(a.lo)
        bracket += TWO * Interval(comb(k,j))**a * (b*sinh_lo - k*cosh_hi)
    factor = a/TWO**(k*a+1) * (ONE-v**2)**(k*a/TWO-1)
    return factor*bracket

def certify(k, target):
    # Store both alpha and t in common dyadic units. Include t = 0
    # using the limit of the paired hyperbolic terms.
    unit = 2**18
    todo = [(3*unit,285*unit//64,0,3*unit//4), (3*unit,285*unit//64,3*unit//4,unit)]
    accepted = 0
    while todo:
        a0,a1,t0,t1 = todo.pop()
        a = enclosure(a0,a1,unit)
        if t1 <= 3*unit//4:
            bound = hyperbolic_lower(k,a,t0,t1,unit)
        else:
            t = enclosure(t0,t1,unit)
            bound = derivative(k,a,t)/(TWO*t)
        if bound.lo > target.hi:
            accepted += 1
            continue
        if (a1-a0) >= (t1-t0)*8:
            am = (a1+a0)//2
            assert am > a0, (k,a0,a1,t0,t1,bound)
            todo.extend([(a0,am,t0,t1),(am,a1,t0,t1)])
        else:
            tm = (t1+t0)//2
            assert tm > t0, (k,a0,a1,t0,t1,bound)
            todo.extend([(a0,a1,t0,tm),(a0,a1,tm,t1)])
    print(k,'PASS',accepted, 'boxes',flush=True)


def verify_constants():
    endpoint = Interval(285)/64
    lo = Interval(3)
    c = Interval(9)/10
    for a in (lo,endpoint):
        assert (a*(a-1)/TWO**a).lo > (Interval(7)/10).hi
        assert (4*(Interval(3)/2)**a - c*(4+TWO**a)).lo > 0

    # The penalty is (-lower bound for d2) after the factor (3/2)^alpha.
    # We can bound it on a dyadic subdivision, with no derivative estimates.
    unit=2**16
    todo=[(3*unit,285*unit//64)]
    stop=Interval(69)/200
    count=0
    while todo:
        a0,a1=todo.pop()
        a=enclosure(a0,a1,unit)
        penalty=a*(Interval(3)/8)**a*(TWO**a-4*a+2)
        if penalty.hi < stop.lo:
            count+=1
            continue
        mid=(a0+a1)//2
        assert a0 < mid
        todo.extend([(a0,mid),(mid,a1)])
    print('constants PASS',count,'intervals',flush=True)

if __name__ == '__main__':
    verify_constants()
    certify(3,Interval(6)/125)
    certify(4,ONE/1000)

