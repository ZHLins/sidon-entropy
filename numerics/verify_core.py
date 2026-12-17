"""Numerical checks for Renyi Entropy of Unordered Samples and Sums on Sidon Sets.
Python standard library. Deterministic, CPU only. Run python verify_core.py.
No part of a proof depends on these finite tests.
"""
from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product, combinations_with_replacement as cwr
from math import expm1, factorial as fac, fsum, log, log2, prod
from random import Random

def compositions(total, n):
    if n == 1:
        yield (total,)
    else:
        for i in range(total + 1):
            for tail in compositions(total-i,n-1):
                yield (i,)+tail

def binary():
    # Work in odds r=a/(1-a). Differentiate the power sum directly.
    with localcontext() as ctx:
        ctx.prec=85
        def root(f,l,r):
            assert f(l)<0<f(r)
            for _ in range(210):
                m=(l+r)/2
                if f(m)>0: r=m
                else: l=m
            return (l+r)/2
        beta=root(lambda u:D(2)**(u-1)-(2*u-1),D(3),D(4))
        print('beta = %.15f (display rounded)'%float(beta))
        print('beta (Decimal) =',str(beta)[:49])
        assert D('3.65986117791917')<beta<D('3.65986117791919')
        last=D('.5')
        for u in [beta+D('1e-15'),D('3.66'),D(4),D(8),D(13),D(100),D(10000)]:
            def score(r):
                return ((r**(2*u-1)-1)/(r-1))/(2*r)**(u-1)-1
            r=root(score,1+D('1e-23'),D(2))
            a=r/(1+r)
            power=lambda x:sum(z**u for z in (x*x,2*x*(1-x),(1-x)**2))
            assert last<a<D(2)/3 and power(a)<min(power(D('.5')),power(D(2)/3))
            print('alpha',str(u)[:19], 'a =',str(a)[:21])
            last=a
        # Opposite signs for two different means at exactly the same order.
        for u,p,improves in [(D('1.01'),D(2)**-120,True),
                              (D('1.01'),D('.02'),False),(D('2'),D('.02'),True)]:
            def output(v):
                return ((1-p)**2-v,2*p*(1-p)+2*v,p*p-v)
            diff=sum(x**u for x in output(p*p/4))-sum(x**u for x in output(0))
            assert diff!=0 and (diff<0)==improves
            print('fixed mean %.6g order %s power change %.8e'%(p,u,diff))
    # Direct integer binary grid, no majorization reduction.
    for i,j in product(range(301),repeat=2):
        x,y,z=(300-i)*(300-j),i*(300-j)+j*(300-i),i*j
        assert y*y-4*x*z==300**2*(i-j)**2
        assert max(x,y,z)>=40000 and ((max(x,y,z)==40000)==(i==j and i in (100,200)))
    print('PASS binary infinity and discriminant: 90601 pairs')

def exact_sums():
    for n,b in [(3,18),(4,8),(5,5)]:
        A=[3**i for i in range(n)]
        rows=list(compositions(b,n))
        u=(b//n,)*n
        for p,q in cwr(rows,2):
            hist=Counter()
            for i,j in product(range(n),repeat=2):
                hist[A[i]+A[j]]+=p[i]*q[j]
            assert len(hist)==n*(n+1)//2
            assert (0 not in hist.values())==(min(p+q)>0)
            assert max(hist.values())>=2*u[0]**2
            assert (max(hist.values())==2*u[0]**2)==(p==q==u)
            for a in (2,3,4,12,13,14,50,100):
                target=u[0]**(2*a)*(n+n*(n-1)//2*2**a)
                got=sum(x**a for x in hist.values())
                assert got>=target and (got==target)==(p==q==u)
        print('PASS integer sums n=%d denominator=%d pairs=%d (exchange reduced)'%
              (n,b,len(rows)*(len(rows)+1)//2))

def support():
    # Rational certificate for the two endpoint quadratic bounds.
    el=sum(F(1,fac(k)) for k in range(5))
    eu=el+F(1,fac(5))*F(6,5)
    assert F(8,3)<el<eu<F(11,4)
    assert 1<10/eu**2<10/el**2<2 and F(2,3)<50/eu**4<50/el**4<1
    assert 4*9**13>17*8**13
    assert 398*F(9,10)**99+F(99,90)-2<0
    with localcontext() as ctx:
        ctx.prec=78
        for a in map(D,['3','3.65986117791918','4','12.99999','13','13.00001','100','500']):
            for k in [0,1,50,99,100,101,149,150,151,200,300]:
                x=D(k)/100
                f=(x**(2*a)+(x*(3-x))**a) if k<=150 else 2*(D('1.5')*x)**a
                line=1+D(2)**a+a*(2+D(2)**(a-1))*(x-1)
                assert (f>line if k!=100 else abs(f-line)<=f*D('1e-70'))
            for sign in (-1,1):
                x=1+sign*D('1e-25')
                gap=x**(2*a)-1-2*a*(x-1)+D(2)**a*((x*(3-x)/2)**a-1-a*(x-1)/2)
                assert gap>0
    print('PASS curvature endpoints, negative curvature witness, both branches and near contact')

def multinomial(z,m):
    return fac(sum(z))*prod(x**k/fac(k) for k,x in zip(z,m))

def categorical(rows):
    # Enumerate words directly, using integer row weights with a common denominator.
    h=len(rows)
    b=sum(rows[0])
    active=[i for i,c in enumerate(zip(*rows)) if sum(c)]
    n=len(active)
    m=[sum(row[i] for row in rows)/(h*b) for i in active]
    B=fsum((row[i]/b-x)**2 for row in rows for i,x in zip(active,m))
    P=Counter()
    for word in product(active,repeat=h):
        P[tuple(word.count(i) for i in active)]+=prod(row[i] for row,i in zip(rows,word))
    assert sum(P.values())==b**h
    z=list(compositions(h,n))
    p=[P[k]/b**h for k in z]
    M=[multinomial(k,m) for k in z]
    U=[multinomial(k,[1/n]*n) for k in z]
    assert abs(fsum(M)-1)<1e-12
    H=lambda row:-fsum(v*log2(v) for v in row if v)
    kl=fsum(x*log2(x/y) for x,y in zip(p,M) if x)
    gap=H(M)-H(p)-kl-log2(h/(h-1))*B/2
    assert H(U)>=H(M)-2e-12 and gap>=-2e-12
    if h==2: assert abs(gap)<2e-12
    lam=h*(1-(h-1)*log(h/(h-1)))
    assert lam>=.5
    # Use the original alphabet, including categories absent from all draws.
    N=len(rows[0])
    allmean=[sum(col)/(h*b) for col in zip(*rows)]
    # Compute the uniform multinomial entropy from binomial expectations.
    def uniform_entropy():
        term=fsum(fac(h)/(fac(k)*fac(h-k))*(1/N)**k*(1-1/N)**(h-k)*log2(fac(k))
                  for k in range(h+1))
        return h*log2(N)-log2(fac(h))+N*term
    penalty=lam/(2*log(2))*fsum((x-1/N)**2 for x in allmean)
    assert uniform_entropy()-H(M)>=penalty-3e-12
    assert uniform_entropy()-H(p)>=penalty+kl+log2(h/(h-1))*B/2-3e-12
    for g in (.001,.2,.5,.99,1.,1.5):
        bound=-expm1(g*log(1-1/h))*B/2
        dif=fsum((y-x)*expm1(-g*log(y)) for x,y in zip(p,M))
        assert dif>=bound-3e-11
        if g<1:
            a=1-g
            Q=lambda v:fsum(x**a for x in v)
            assert Q(U)>=Q(M)-2e-11 and Q(M)-Q(p)>=a*dif-2e-11

def matrix():
    # Test the actual conditional matrix from multinomial probabilities, not a surrogate.
    m=[F(1,11),F(3,11),F(7,11)]
    d=[F(-2,9),F(1,3),F(-1,9)]
    total=0
    for h in range(2,11):
        for r in compositions(h-2,3):
            for g in (1,2,3):
                K=[[multinomial([r[k]+(k==i)+(k==j) for k in range(3)],m)**(-g)
                    for j in range(3)] for i in range(3)]
                C=(prod(F(fac(k))/x**k for k,x in zip(r,m))/fac(h))**g
                v=[((k+1)/x)**g for k,x in zip(r,m)]
                left=sum(d[i]*d[j]*K[i][j] for i,j in product(range(3),repeat=2))
                right=C*sum(x*y for x,y in zip(v,d))**2+sum(
                    d[i]**2*K[i][i]*(1-F(k+1,k+2)**g) for i,k in enumerate(r))
                assert left==right and left>=(1-F(h-1,h)**g)*sum(x*x for x in d)
                total+=1
    print('PASS exact conditional decompositions',total)
    # Independent Gamma product limit in the original argument.
    for k in range(10):
        last=0
        for L in (1,10,100,1000):
            v=prod(F(j,j+k) for j in range(1,L+1))*L**k
            assert last<=v==F(L**k*fac(L)*fac(k),fac(L+k))<=fac(k)
            last=v
    print('PASS exact finite Gamma moment bases')
    
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    binary()
    support()
    exact_sums()
    matrix()
    num=0
    for h in (2,3,4,5):
        for rows in cwr(list(compositions(3,3)),h):
            categorical(rows)
            num+=1
    print('PASS ternary categorical denominator 3, h=2..5, unordered tuples',num)
    rng=Random(517)
    for n,h in [(4,4),(5,3),(3,7),(2,9)]:
        for _ in range(30):
            rows=[]
            for j in range(h):
                cuts=[0]+sorted(rng.choices(range(101),k=n-1))+[100]
                rows.append([b-a for a,b in zip(cuts,cuts[1:])])
            categorical(rows)
    print('PASS 120 additional categorical tuples, seed 517')
    print('PASS global Shannon bound including zero categories on all categorical tuples')

