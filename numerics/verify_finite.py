"""Diagnostic for Theorem 6. Uses NumPy and SciPy on CPU; no files read."""
from collections import defaultdict
import math
import numpy as np
from scipy.special import softmax, gammaln, logsumexp
from scipy.optimize import least_squares

def counts(n,h):
    if n == 1:
        yield (h,)
    else:
        for j in range(h+1):
            for z in counts(n-1,h-j):
                yield (j,)+z

def pmf(rows):
    n = rows.shape[1]
    mass = {(0,)*n:1.}
    for row in rows:
        nxt = defaultdict(float)
        for z,p in mass.items():
            for i,v in enumerate(row):
                y=list(z)
                y[i]+=1
                nxt[tuple(y)] += p*v
        mass=nxt
    return mass

def test(rows,alpha):
    mu=rows.sum(0)
    rows=rows[:,mu>0]
    mu=rows.sum(0)
    h,n=rows.shape
    z=np.array(list(counts(n,h)))
    mass=pmf(rows)
    P=np.array([mass[tuple(y)] for y in z])
    logfac=gammaln(z+1).sum(1)
    def lam(v):
        return softmax(z @ np.r_[v,0.] - alpha*logfac)
    def f(v):
        return (lam(v) @ z-mu)[:-1]
    def jac(v):
        w=lam(v)
        b=(z-w@z)[:,:-1]
        return (b.T*w) @ b
    v=least_squares(f,np.zeros(n-1),jac=jac,xtol=1e-14,gtol=1e-14,ftol=1e-14,max_nfev=1000).x
    w=lam(v)
    err=max(abs(w@z-mu))
    assert err<1e-9,(err,mu,alpha)
    lr=(np.r_[v,0.]-np.log(mu))/(alpha-1)
    lr-=logsumexp(lr)
    lm=gammaln(h+1)+z@lr-logfac
    M=np.exp(lm)
    assert abs(M.sum()-1)<1e-10
    K=math.factorial(h)/h**h
    W=w*np.exp(logfac-z@np.log(mu))
    lower=W@P/K
    upper=W@M/K
    support=softmax((alpha-1)*lm)
    gap=support@(P-M)
    diff=logsumexp(alpha*np.log(P[P>0]))-logsumexp(alpha*lm)
    assert lower>=1-2e-9 and upper<=1+2e-9 and gap>=-1e-9 and diff>=-1e-8
    assert max(abs(support-W/W.sum()))<1e-10
    if np.max(abs(rows-rows.mean(0)))>1e-5:
        assert diff>0
    # Directly differentiate the explicit degree-h polynomial. Test all
    # Hessians of derivatives of total order h-2 on selected instances.
    if h<=4:
        lookup={tuple(y):w0*math.exp(f) for y,w0,f in zip(z,w,logfac)}
        E=np.eye(n,dtype=int)
        for nu in counts(n,h-2):
            H=np.array([[lookup[tuple(nu+ei+ej)] for ej in E] for ei in E])
            H/=np.max(H)
            assert np.linalg.eigvalsh(H)[-2]<1e-10
    return err,lower,upper,gap,diff

rng=np.random.default_rng(581743)
print('Mean fit and both coefficient bounds, linear comparison and log-power gap')
for a in (1.01,1.25,1.5,2.,2.75,3.66,5.,9.,16.):
    results=[]
    for h,n in [(2,3),(3,3),(4,5),(5,3),(6,4),(7,3)]:
        for i in range(24):
            x=rng.integers(0,12,(h,n)).astype(float)
            x[:,0]+=1
            x[0,1]+=1
            if i==0: x[:]=1
            elif i==1: x[:]=x[0]
            elif i==2: x[:,-1]=0
            elif i==3: x=np.eye(n)[np.arange(h)%n]
            elif i==4: x[:]=np.arange(1,n+1)
            results.append(test(x/x.sum(1)[:,None],a))
    t=np.array(results)
    print('order %5g  samples %3d  max mean error %.1g  min lower %.10f  max upper %.10f  min gap %.2g  min log gap %.2g' %
          (a,len(t),t[:,0].max(),t[:,1].min(),t[:,2].max(),t[:,3].min(),t[:,4].min()))
print('PASS. Floating point diagnostics only.')
