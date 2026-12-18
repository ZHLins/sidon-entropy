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


from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations,combinations_with_replacement
from math import exp,log,factorial,prod
from pathlib import Path
import sys

A0=F('4.45')
AL=F('13.62064664')
AR=F('13.62064665')
SIGMA=F(101,100)
M=F(24,625)
QREF=tuple(F(a,4500) for a in (1384,779,779,779,779))
PAIRS=list(combinations(range(5),2))
OUT=[]
for w in combinations_with_replacement(range(5),4):
    c=Counter(w)
    OUT.append((tuple(c[i] for i in range(5)),factorial(4)//prod(factorial(x) for x in c.values())))
assert len(OUT)==70
ROOT=tuple(tuple(F(1,32)+(F(27,32)/k if i<k else 0) for i in range(5)) for k in range(1,6))

def point(x):
    x=F(x)
    return Interval(x.numerator)/x.denominator

@lru_cache(maxsize=120000)
def lnint(n):
    return Interval(n).ln()

@lru_cache(maxsize=65000)
def lnrat(x):
    return lnint(x.numerator)-lnint(x.denominator)

LC=tuple(lnrat(F(c)/M) for w,c in OUT)
LCF=tuple(log(float(F(c)/M)) for w,c in OUT)

@lru_cache(maxsize=45000)
def ln_uniform(a):
    ai=point(a)
    mass_sum=(ONE+6*TWO**(-ai)+2*Interval(4)**(-ai)
                 +4*Interval(6)**(-ai)+Interval(24)**(-ai))
    return (5*mass_sum).ln()

def sum_down(items):
    value=Decimal(0)
    for x in items:value=DOWN.add(value,x)
    return value

def sum_up(items):
    value=Decimal(0)
    for x in items:value=UP.add(value,x)
    return value

def prove_weighted(vs,a0,a1):
    # Floats choose a candidate witness. All its inequalities are checked
    # using rational geometry and directed interval operations.
    logs=tuple(log(float(sum(v[i] for v in vs)/5)) for i in range(5))
    center=float((a0+a1)/2)
    score=[center*(lc+sum(wi*l for wi,l in zip(w,logs) if wi)) for (w,c),lc in zip(OUT,LCF)]
    m=max(score)
    terms=[exp(y-m) for y in score]
    tot=sum(terms)
    logs_V=[[lnrat(x).lo for x in v] for v in vs]
    for scale in (10**10,10**15):
        wts=[round(y/tot*scale) for y in terms]
        W=sum(wts)
        assert W>0 and all(isinstance(w,int) and w>=0 for w in wts)
        counts=[sum(k*w[i] for k,(w,c) in zip(wts,OUT)) for i in range(5)]
        neg_ent=sum_up(UP.multiply(Decimal(w),lnint(w).hi) for w in wts if w)
        entropy=DOWN.subtract(DOWN.multiply(Decimal(W),lnint(W).lo),neg_ent)
        cmin=sum_down(DOWN.multiply(Decimal(w),v.lo) for w,v in zip(wts,LC) if w)
        vmin=min(sum_down(DOWN.multiply(Decimal(k),x) for k,x in zip(counts,v) if k) for v in logs_V)
        slope=Interval(DOWN.add(cmin,vmin))
        if all(DOWN.add(entropy,(point(a)*slope).lo) >
               UP.multiply(Decimal(W),ln_uniform(a).hi) for a in (a0,a1)):
            return
    raise ArithmeticError(f"weighted simplex certificate failed on {a0} to {a1}")

def traverse(mode,left,right):
    stream=iter(Path(__file__).with_name(f'partition_{mode}.txt').read_text(encoding='ascii').strip())
    tally=Counter()
    def visit(vs,a0,a1):
        op=next(stream,None)
        assert op is not None, 'missing subtree'
        tally[op]+=1
        if op=='L':
            assert all(max(v)<=SIGMA*min(v) for v in vs)
        elif op=='B':
            assert mode=='window'
            for v in vs:
                r=[x/y for x,y in zip(v,QREF)]
                assert max(r)<=SIGMA*min(r)
        elif op=='W':
            prove_weighted(vs,a0,a1)
        elif op=='A':
            mid=(a0+a1)/2
            visit(vs,a0,mid)
            visit(vs,mid,a1)
        elif op in '0123456789':
            i,j=PAIRS[int(op)]
            mid=tuple((a+b)/2 for a,b in zip(vs[i],vs[j]))
            l=list(vs);l[i]=mid
            r=list(vs);r[j]=mid
            visit(tuple(l),a0,a1)
            visit(tuple(r),a0,a1)
        else:
            raise ValueError(f'Unknown operation {op}')
    visit(ROOT,left,right)
    assert next(stream,None) is None
    print(mode,'PASS:',sum(tally.values()),'nodes;',tally['W'],'weighted leaves;',
          tally['L'],'uniform leaves;',tally['B'],'biased leaves',flush=True)

def verify_uniform_ball():
    stack=[(A0,AR)]
    count=0
    while stack:
        l,r=stack.pop()
        a=Interval(point(l).lo,point(r).hi)
        t=TWO**(-a);four=Interval(4)**(-a);six=Interval(6)**(-a);tt=Interval(24)**(-a)
        L=(ONE+21*t+12*four+34*six+16*tt)/(5*(ONE+6*t+2*four+4*six+tt))
        if (a*L).lo > (point(F(4,5))*point(SIGMA)**(4*a+1)).hi:
            count+=1
        else:
            m=(l+r)/2
            assert r-l>F(1,2**14)
            stack.extend([(l,m),(m,r)])
    print('uniform Hessian PASS:',count,'order intervals',flush=True)

def four_peak():
    def b(j):return F(j**j,factorial(j))
    vals=[]
    for s in range(4,9):
        d,r=divmod(s,4)
        vals.append(F(24,s**4)*b(d)**(4-r)*b(d+1)**r)
    return min(vals)

def ratios(p):
    return [F(c)*prod(x**k for x,k in zip(p,z))/M for z,c in OUT]

def info_biased(a):
    values=ratios(QREF)
    raw=[point(t)**a for t in values]
    total=sum(raw,ZERO)
    mu=sum((w*z[0] for w,(z,c) in zip(raw,OUT)),ZERO)/total
    h1=sum((w*z[0]**2 for w,(z,c) in zip(raw,OUT)),ZERO)/total
    small=sum((w*(z[1]-z[2])**2 for w,(z,c) in zip(raw,OUT)),ZERO)/(2*total)
    heavy=(h1-mu**2)*point(F(5,4))
    return values,total,mu,small,heavy

def verify_biased_ball():
    a=Interval(point(AL).lo,point(AR).hi)
    values,total,mu,small,heavy=info_biased(a)
    cov=Interval(min(small.lo,heavy.lo))
    lower=a**2 * point(SIGMA)**(-4*a)*cov-4*a*point(SIGMA*max(QREF))
    assert lower.lo>1,lower.lo
    delta=mu-4*point(QREF[0])
    deltaabs=Interval(max(delta.hi,delta.lo.copy_negate()))
    assert (a*point(F(3,2))*deltaabs).hi < point(F(1,10000)).lo
    assert point(F(2,250)).exp().hi < point(SIGMA).lo
    assert ((point(F(8,10000))).exp()*point(max(values))).hi < point(F(998,1000)).lo
    bred=info_biased(point(AR))[1].ln()
    assert (ln_uniform(AR)-bred).lo > 0
    print('biased Hessian, interior minimizer and upper endpoint PASS',flush=True)

if __name__=='__main__':
    assert four_peak()==F(2,27)
    R=F(31,32)**4*four_peak()/M
    u4=5*(1+6*F(1,2)**4+2*F(1,4)**4+4*F(1,6)**4+F(1,24)**4)
    assert R>1 and R**4>u4
    assert F(6,2**13)+F(28,4**13)<F(1,1000)
    verify_uniform_ball()
    verify_biased_ball()
    modes=sys.argv[1:] or ['window','lower']
    if not modes or set(modes) - {'window','lower'}:
        raise ValueError('Expected lower or window')
    if 'window' in modes:traverse('window',AL,AR)
    if 'lower' in modes:traverse('lower',A0,AL)

