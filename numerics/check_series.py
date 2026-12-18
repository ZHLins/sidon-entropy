"""Independent numerical cross-check of the local stationary branch.
The 625 words are counted directly. No claim of a finite-order global optimum.
"""
from decimal import Decimal as D, localcontext
from itertools import product
from collections import Counter

def check():
    hist=Counter(tuple(w.count(i) for i in range(5)) for w in product(range(5),repeat=4))
    groups=Counter((z[0],m) for z,m in hist.items())
    assert sum(hist.values())==625 and len(hist)==70
    peak=max(m*2**z[0] for z,m in hist.items())
    modal=Counter(z[0] for z,m in hist.items() if m*2**z[0]==peak)
    assert peak==48 and modal=={1:4,2:6}
    print('625 words, 70 count vectors. Modes by heavy count',sorted(modal.items()))
    print('Local stationary branch only. Decimal bisection, 85 significant digits.')
    print('a       heavy p                a*(p-1/3)          a^2*(p-1/3-c/a)     a^2*(log(t/2)+log(3)/a)')
    c=-2*D(3).ln()/9
    print('c =', c)
    prev=None
    for a in (32,64,128,256,512,1024,2048,4096):
        def score(t):
            return sum(n*(D(m)*t**j/peak)**a*(j*(4+t)-4*t) for (j,m),n in groups.items())
        lo=D(2)-D(4)/a
        hi=D(2)
        assert score(lo)<0<score(hi)
        for _ in range(220):
            t=(lo+hi)/2
            if score(t)<0: lo=t
            else: hi=t
        assert score(lo)<0<=score(hi)
        t=(lo+hi)/2
        p=t/(4+t)
        scaled=a*(p-D(1)/3)
        r=a*(scaled-c)
        w=a*(a*(t/D(2)).ln()+D(3).ln())
        print(f'{a:<7} {p:.17f}   {scaled:.14f}   {r:.14f}   {w:.14f}')
        if prev is not None: assert abs(scaled-c)<abs(prev-c)
        prev=scaled
    assert abs(prev-c)<D('0.001')

if __name__=='__main__':
    with localcontext() as ctx:
        ctx.prec=85
        check()
