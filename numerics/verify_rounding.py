"""Exact tests of the ceiling comparison and optimal equality cases.
Only Python's standard library is needed. These tests sample the hypotheses.
"""
from itertools import combinations_with_replacement, product
from collections import Counter
from fractions import Fraction as F
from math import factorial as fac, prod, ceil
from random import Random
from functools import lru_cache

def check(v, msg):
    if not v:
        raise ValueError(msg)

def parts(s, n):
    if n == 1:
        yield (s,)
    else:
        for i in range(s+1):
            for t in parts(s-i, n-1):
                yield (i,)+t

def law(rows):
    # Count convolution, maintaining integer coefficients.
    n=len(rows[0])
    g={(0,)*n:1}
    scale=1
    for row in rows:
        f=Counter()
        for z,w in g.items():
            for i,c in enumerate(row):
                if c:
                    f[z[:i]+(z[i]+1,)+z[i+1:]]+=c*w
        g=f
        scale*=sum(row)
    return g,scale

@lru_cache(None)
def D(h,l):
    return F(fac(h),sum(l)**h)*prod(F(j**j,fac(j)) for j in l)

@lru_cache(None)
def optimum(h,n):
    choices=[]
    for s in range(h,h+n+1):
        u,v=divmod(s,n)
        l=(u,)*(n-v)+(u+1,)*v
        choices.append((D(h,l),l))
    choices.sort()
    check(choices[0][0]<choices[1][0],(h,n,'tie'))
    return choices[0]

@lru_cache(None)
def targets(h,n):
    val,l=optimum(h,n)
    return val,tuple(F(x,sum(l)) for x in l)

@lru_cache(None)
def rounding_info(h,n,d,cols):
    l=tuple((v+d-1)//d for v in cols)
    return l,D(h,l),targets(h,n)

def test(rows):
    n,h=len(rows[0]),len(rows)
    d=sum(rows[0])
    check(all(sum(row)==d for row in rows),rows)
    cols=tuple(map(sum,zip(*rows)))
    l,t,(u,sortq)=rounding_info(h,n,d,cols)
    g,scale=law(rows)
    M=max(g.values())
    near=max((w for z,w in g.items() if all((c//d<=a<=b) for a,b,c in zip(z,l,cols))),default=0)
    check(near*t.denominator>=scale*t.numerator,('near',rows,l,near,scale,t))
    ceilEq=(M*t.denominator==scale*t.numerator)
    fixed=(len(set(rows))==1 and all(x*sum(l)==d*j for x,j in zip(rows[0],l)))
    check((near*t.denominator==scale*t.numerator)==fixed,('restricted equality',rows,l))
    check(ceilEq==fixed,('strong equality',rows,l))
    check(t>=u,('integer',h,n,l))
    eq=(M*u.denominator==scale*u.numerator)
    pred=(len(set(rows))==1 and tuple(F(x,d) for x in sorted(rows[0]))==sortq)
    check(eq==pred,('equality',rows,u))
    return eq

def direct(h,n):
    value,l=optimum(h,n)
    # For the predicted optimizer check by enumerating all ordered words.
    g=Counter()
    for word in product(range(n),repeat=h):
        g[tuple(word.count(i) for i in range(n))]+=prod(l[i] for i in word)
    check(F(max(g.values()),sum(l)**h)==value,(h,n,value,l))
    check(test((l,)*h),'optimum')
    print('h=%d n=%d optimal weights %s / %d max atom %s'%(h,n,l,sum(l),value))

def main():
    for h,n in [(2,2),(3,3),(4,3),(4,5),(5,5),(6,4),(7,3),(5,6)]:
        direct(h,n)
    total=hits=0
    for n,h,d in [(3,3,5),(3,4,4),(3,5,3),(3,6,3),(4,3,4),(4,4,3),(5,4,2),(5,3,3)]:
        count=0
        for rows in combinations_with_replacement(list(parts(d,n)),h):
            hits+=test(rows)
            count+=1
        total+=count
        print('grid n=%d h=%d denominator=%d tested=%d'%(n,h,d,count))
    rng=Random(420090)
    for idx in range(500):
        n,h=rng.randint(2,6),rng.randint(2,8)
        d=rng.choice([7,19,31,73])
        rows=[]
        for j in range(h):
            cuts=sorted([0,d]+rng.choices(range(d+1),k=n-1))
            rows.append(tuple(b-a for a,b in zip(cuts,cuts[1:])))
        hits+=test(tuple(rows))
    print('PASS',total,'grid tuples up to sender permutation + 500 random tuples. Global equality hits:',hits)

if __name__=='__main__':
    main()
