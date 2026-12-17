"""Additional independent checks for the manuscript. Python 3.10+, mpmath.
Run python verify_extensions.py. No training or external data are used.
"""
from math import factorial as fac, prod, comb, log2, fsum
from fractions import Fraction as F
from itertools import combinations_with_replacement as cwr
from collections import defaultdict
from random import Random
from mpmath import mp
mp.dps = 90

def check(v, msg):
    if not v:
        raise ArithmeticError(str(msg))

def parts(s, n):
    if n == 1:
        yield (s,)
    else:
        for j in range(s+1):
            for rest in parts(s-j,n-1):
                yield (j,)+rest

def multinomial_num(z, p):
    return fac(sum(z)) // prod(fac(i) for i in z) * prod(x**i for x,i in zip(p,z))

def pmf(rows):
    n = len(rows[0])
    d = {(0,)*n: 1}
    for row in rows:
        e = defaultdict(int)
        for z, w in d.items():
            for i, a in enumerate(row):
                t = z[:i]+(z[i]+1,)+z[i+1:]
                e[t] += w*a
        d = dict(e)
    return d

def critical():
    two = mp.mpf(2)
    beta = mp.findroot(lambda x: 2*x-1-two**(x-1), (3,4))
    b = 2*beta-1
    A, B = b*mp.log(2)-2, b*(b*b-1)/6
    target = [mp.sqrt(A/B)/2, A*A/(4*B*(beta-1)*mp.log(2)), 2*mp.log(2)/9]
    def best(a):
        # Log derivative condition in odds, independent of hyperbolic evaluation.
        def g(r):
            return (a-1)*mp.log(r/2)+mp.log(r/(r-1))+mp.log1p(-r**(1-2*a))
        lo, hi = 1+mp.mpf('1e-22'), two
        check(g(lo)<0 and g(hi)>0,'root bracket')
        for _ in range(250):
            r = (lo+hi)/2
            if g(r)<0: lo=r
            else: hi=r
        return r/(1+r)
    def power(a,p):
        return p**(2*a)+(1-p)**(2*a)+(2*p*(1-p))**a
    print('beta',mp.nstr(beta,26))
    print('constants for bias, entropy gain, large-order tail:',*[mp.nstr(x,15) for x in target])
    for d in (4,8,12,16):
        t = mp.mpf(10)**d
        a=beta+1/t
        p=best(a)
        gain=mp.log(power(a,two/4)/power(a,p),2)/(a-1)
        test=[(p-two/4)*mp.sqrt(t),gain*t*t,(two/3-best(1+t))*t]
        err=max(abs(v/w-1) for v,w in zip(test,target))
        check(err<10/t,(d,err))
        print('10^-%d and order 1+10^%d, max relative error'%(d,d),mp.nstr(err,7))

def modes():
    trials=0
    for n in range(2,8):
        for h in range(2,10):
            def cost(s):
                u,v=divmod(s,n)
                return F(fac(h),s**h)*F(u**u,fac(u))**(n-v)*F((u+1)**(u+1),fac(u+1))**v
            D=[cost(s) for s in range(h,h+n+1)]
            check(all(x*y>z*z for x,z,y in zip(D,D[1:],D[2:])),(n,h,D))
            check(D.count(min(D))==1,(n,h))
            if n==2: check(D.index(min(D))==1,(h,D))
            if (n,h)==(5,4): check(D[2]==min(D)==F(1,27),D)
            # Check each candidate directly, then every sorted law on several grids.
            counts=list(parts(h,n))
            for s in range(h,h+n+1):
                u,v=divmod(s,n)
                p=(u,)*(n-v)+(u+1,)*v
                value=F(max(multinomial_num(z,p) for z in counts),s**h)
                check(value==cost(s),(n,h,s))
            if n<=5 and h<=7:
                for den in (5,8,11):
                    for p in parts(den,n):
                        if p!=tuple(sorted(p)): continue
                        value=F(max(multinomial_num(z,p) for z in counts),den**h)
                        check(value>=min(D),(n,h,p))
                        if value==min(D):
                            s=h+D.index(value)
                            u,v=divmod(s,n)
                            check(tuple(x*s for x in p)==tuple(den*x for x in (u,)*(n-v)+(u+1,)*v),p)
                        trials+=1
    check(70*625**128<5*648**128,'order 128 witness')
    print('PASS 48 (n,h) mode ranges and',trials,'ordered grid laws, exact arithmetic')
    un=pmf([(1,)*5]*4)
    bi=pmf([(2,1,1,1,1)]*4)
    check(F(max(un.values()),625)==F(24,625) and F(max(bi.values()),1296)==F(1,27),'modal check')
    a=128
    ratio=F(sum(x**a for x in bi.values())*625**a,sum(x**a for x in un.values())*1296**a)
    check(ratio<1,'global counterexample')
    print('4 draws and 5 symbols, order 128 gain (bits)',-log2(float(ratio))/127)

def majorization():
    total=0
    for h in range(2,10):
        grid=4
        # Comparators on a rational mesh. Sorting uses integer numerators.
        m=120
        candidates=[]
        for t in range(1,m):
            prob=sorted([comb(h,i)*t**i*(m-t)**(h-i) for i in range(h+1)], reverse=True)
            candidates.append([sum(prob[:i])*grid**h for i in range(1,h+1)])
        opt=max(comb(h,i)*((h+1)//2)**i*((h+2)//2)**(h-i) for i in range(h+1))
        for v in cwr(range(grid+1),h):
            x=[1]
            for p in v:
                x=[(grid-p)*a+p*b for a,b in zip(x+[0],[0]+x)]
            check(max(x)*(h+1)**h>=opt*grid**h,(v,'min-entropy'))
            if len(set(v))==1: continue
            x.sort(reverse=True)
            sums=[sum(x[:i])*m**h for i in range(1,h+1)]
            check(any(z!=sums and all(a>=b for a,b in zip(sums,z)) for z in candidates),(h,v))
            total+=1
    print('PASS strict binomial majorization on',total,'heterogeneous tuples, exact arithmetic')

def hessian():
    rng=Random(519)
    trials=0
    for h,n in ((2,2),(3,2),(3,3),(4,3),(4,5),(6,3),(7,4)):
        base=pmf([(1,)*n]*h)
        H=-fsum(x/n**h*log2(x/n**h) for x in base.values())
        C=h*log2(n)-log2(fac(h))+n*fsum(comb(h,i)*(n-1)**(h-i)/n**h*log2(fac(i)) for i in range(h+1))
        check(abs(H-C)<1e-11,(n,h,'capacity'))
        for a in (2,3,6):
            Q=sum(b**a for b in base.values())
            L=F(sum(x**a*sum((n*i-h)**2 for i in z) for z,x in base.items()),Q*n*n*(n-1))
            check(0<L<F(h,n),(n,h,L))
            for case in range(3):
                d=[]
                for j in range(h):
                    row=[rng.randint(-2,2) for _ in range(n-1)]
                    d.append(row+[-sum(row)])
                if case==0: d=[d[0]]*h
                if case==1: d=[d[0],[-x for x in d[0]]]+[[0]*n]*(h-2)
                v=[F(sum(row[i] for row in d),h) for i in range(n)]
                v2=sum(x*x for x in v)
                B=sum(x*x for row in d for x in row)-h*v2
                predict=F(a*n*n,2)*((a*L-F(h,n))*v2+(F(h,n)-L)*B/(h*(h-1)))
                # Extract [t^2] by exact interpolation at 0,1,...,h*a.
                # Signed polynomial evaluations away from zero are intentional.
                vals=[]
                for j in range(h*a+1):
                    weights=pmf([[1+n*j*x for x in row] for row in d])
                    vals.append(sum(x**a for x in weights.values()))
                poly=[1]
                coeff=F(0)
                for k in range(h*a+1):
                    if k>=2: coeff+=F(vals[0]*poly[2],fac(k)*Q)
                    vals=[y-x for x,y in zip(vals,vals[1:])]
                    poly=[x-k*y for x,y in zip([0]+poly,poly+[0])]
                check(coeff==predict,(h,n,a,case,coeff,predict))
                trials+=1
    print('PASS exact quadratic coefficients via direct count convolution and interpolation:',trials)
    print('PASS joint-decoding capacity at 7 sample/alphabet pairs')

def sharp():
    for n in (2,3,7,13):
        s=mp.mpf('1e-16')
        u=mp.mpf(1)/n
        v=[1,-1]+[0]*(n-2)
        p,q=[u+s*x for x in v],[u-s*x for x in v]
        mass=[x*y for x,y in zip(p,q)]+[p[i]*q[j]+p[j]*q[i] for i in range(n) for j in range(i)]
        gap=2*mp.log(n,2)-1+u+sum(x*mp.log(x,2) for x in mass)
        check(abs(gap/(4*s*s)-mp.mpf('0.5'))<mp.mpf('1e-27'),n)
    print('PASS sharp Shannon constant along opposite perturbations')

if __name__=='__main__':
    critical()
    sharp()
    modes()
    hessian()
    majorization()
