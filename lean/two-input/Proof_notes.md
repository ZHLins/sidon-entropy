# Proof guide for the Sidon entropy checks

This note maps the mathematical claims to the four standalone Lean files. The files use natural logarithms. Changing the unit multiplies every entropy by the same positive constant.

## The observation model

The map \(s:I\times I\to G\) has exactly the fibers of the unordered-pair map, including repeated pairs. The law on ordered pairs is \(p_iq_j\). The mass at \(s(i,i)\) is \(p_iq_i\), and at \(s(i,j)\) for \(i\ne j\) it is \(p_iq_j+q_ip_j\). The lemma `Sidon.transform` in RenyiSidon.lean converts any sum of a function of output mass to a diagonal sum plus half of the ordered off-diagonal sum. Thus zero masses and repeated indices are accounted for explicitly.

In Shannon.lean the entropy is the expected negative log mass of the observed sum. The theorem `Sidon.gu58_real` works over a list of distinct symbols with a normalized constant law \(u\). For \(m=(p+q)/2\), symmetrizing the joint law and comparing it to \(m\otimes m\) gives
\[
 H(s(X,Y))\le 2H(m)-(1-p\cdot q)\log 2.
\]
The coordinate estimate bounds \(p_iq_i\log 2-2m_i\log m_i\) by the tangent to \(x^2\log 2-2x\log x\) at \(u\), with equality only at \(p_i=q_i=u\). The Lean potential is scaled by four. The result is \(-2\log u-(1-u)\log 2\), with the value at the uniform inputs proved explicitly. The final specialization uses Mathlib's real logarithm.

## Direct proof for every alphabet of size at least three

Write \(a>0,\ a\ne1\), \(\phi(t)=(a-1)t^a\), and \(D=\phi'\) on the positive half-line. Maximizing Rényi entropy amounts to minimizing the sum of \(\phi\) over masses. Multiplying all masses by \(n^2\) preserves the minimizers. A key scalar inequality, proved as `Sidon.tangent`, is
\[
 \phi(r^2)+\phi(r(3-r))\ge L(r)
 =(a-1)[1+2^a+a(2+2^a/2)(r-1)]\quad(0\le r\le 3/2),
\]
strict away from \(1\).

Scale the inputs to \(u_i=np_i,v_i=nq_i\). In a fixed row let \(x=(u_i+v_i)/2,\ t=u_iv_i,\ c=(n-1)/2\), and \(e_{ij}=u_iv_j+v_iu_j\). Then \(\frac12\sum_{j\ne i}e_{ij}=nx-t\). The affine lower bound for the row is
\[
 \phi(t)+\tfrac12\sum_{j\ne i}\phi(e_{ij})\ge
 P(x)=\phi(1)+c\phi(2)+[2D(1)+(2c-1)D(2)](x-1).
\]

For \(x>0\) put \(r=\min(x,3/2), z=r^2, w=r(3-r)\) and \(T_w(b)=\phi(w)+D(w)(b-w)\). Apply the supporting lines at \(z\) on the diagonal and \(w\) off the diagonal. Subtracting \(P(x)\) from this lower bound gives exactly
\[
 [\phi(z)+\phi(w)-L(r)]+[D(w)-D(z)](z-t)
 +(c-1)[T_w(2r)-T_2(2r)]
 +[nD(w)-P'](x-r).
\]
The second term is nonnegative since \(t\le x^2\) when \(r=x\) and \(w=z\) otherwise. The point \(w\) lies between 2 and \(2r\), so the third term is nonnegative by convexity and \(c\ge1\). In the last term, \(x>r\) forces \(w=9/4\), when \(nD(w)\ge P'\). At \(x=0\) the row is zero and \(P(0)=L(0)+(c-1)T_2(0)<0\). Equality requires \(r=x=1\) and \(t=1\), hence \(u_i=v_i=1\). Summing cancels the affine correction. See `linearize`, `reduce`, `localEstimate`, `totalEstimate` and `renyi_sidon`.

### The scalar inequality through order three

For \(F(x)=(x^2)^a+[x(3-x)]^a\), put \(t=a-1\) and \(z=x/(3-x)>0\). The normalized curvature is
\[
 F''(x)/(a[x(3-x)]^t)=2(2t+1)z^t+t(1-z)^2/z-2.
\]
For \(0<t\le2\), convexity gives \(2^t\le1+2t\) and \((2z)^t\ge1+t-t/(2z)\) by the exponential and logarithmic tangent bounds. Substitution gives a lower bound \(tz>0\). For \(t=-b,\ 0<b<1\), the expression is negative immediately if \(1-2b<0\). Otherwise \(1-2b\le2^{-b}\) by \(2^b\le1+b\), and \((2z)^{-b}\le1+b((2z)^{-1}-1)\) yields an upper bound \(-bz\). The signed tangent follows by the mean value theorem, with continuity at zero.

### Exact certificates from order three onward

Put \(A_k=(x^2)^k-1-2k(x-1)\) and \(B_k=(x(3-x)/2)^k-1-k(x-1)/2\). The unsigned gap is \(A_a+2^aB_a\). Convexity in the exponent gives \(A_a\ge(a/k)A_k,\ B_a\ge(a/k)B_k\) for \(a\ge k>0\), treating a zero base separately. For \(k\ge3,\ x\ne1\), \(A_k>0\). On \([k,l]\), it therefore suffices to check \(A_k+2^lB_k>0\) when \(B_k<0\). If \(B_k\ge0\), no upper limit on \(a\) is needed.

* On the left of 1 use \((k,l)=(3,4),(4,5)\), followed by \(B_5>0\).
* On the right use \((3,4),(4,5),(5,6),(6,7),(7,9),(9,10),(10,12)\), followed by \(B_{12}>0\).

The case \(x=0\) can be handled directly. Else put \(d=1-x\) on the left or \(d=2x-2\) on the right and \(y=1-d\). After multiplying by \(8^k\), factor out \(d^2\) and homogenize to degree \(2k-2\) using \(d+y=1\). Each resulting coefficient is nonnegative and the pure power of \(d\) has positive coefficient. The eleven expansions appear in the `Sidon.High.aux…` lemmas. Lean proves each identity by ring normalization and checks its sign. The independent integer expansion in verify.py is optional for the mathematics.

## The binary transition

Label one symbol by its probabilities \(p,q\). The three masses in BinaryAll.lean are \(X=pq,\ Y=p(1-q)+q(1-p),\ Z=(1-p)(1-q)\). Orient the labels so that \(X\ge Z\). For \(Y>1/2\) tangent comparison at \((1/4,1/2,1/4)\) strictly improves the objective. Otherwise choose \(m\ge1/2\) with \(2m(1-m)=Y\). Then \(Y^2-4XZ=(p-q)^2\) implies \(X\ge m^2\). Moving the endpoints to \(m^2,(1-m)^2\) improves the signed objective strictly unless \(p=q=m\).

On this diagonal the derivative has the sign of \((a-1)g_a(r)\) for \(r=m/(1-m)>1\), where
\[
 g_a(r)=r^a-r^{1-a}-2^{a-1}(r-1).
\]
For \(a>1\) the derivative of \(g_a\) is strictly increasing on \([1,\infty)\). Since \(g_a(1)=0\), the sign of \(g_a'(1)=2a-1-2^{a-1}\) determines whether a second root exists. At the threshold the fair point is still unique. Substituting \(r=e^{2w}\) yields the manuscript's hyperbolic equation. The Lean theorem is in odds coordinates.

For \(1<a<b\) and a root \(r>1\), rewrite the root equation as
\[
 r^{a-1}=r^{-1}(r^{-1})^{a-1}+(1-r^{-1})2^{a-1}.
\]
Strict convexity of the power \((b-1)/(a-1)\) gives \(g_b(r)<0\). Thus the larger atom increases strictly. This is `Binary.biasStrict`.

## Scope of the evidence

Endpoints.lean treats order zero by counting positive masses and order infinity by bounding the maximum mass. The scalar binary proofs are stated for the explicit three-output law. The change of labels, the hyperbolic substitution, and the conversion of units above are explanatory. No claim is made here of a line-by-line verification of the manuscript, its quantitative Shannon stability formula, endpoint limits of the bias, or the section on more than two senders. The scripts were generated and checked locally with assistance from OpenAI Codex. Human review of the correspondence between definitions and the intended statements remains essential.
